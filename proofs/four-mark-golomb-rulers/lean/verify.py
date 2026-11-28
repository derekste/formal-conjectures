"""Rebuild the four-mark theorem against the pinned statement from PR #8136."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

UPSTREAM_MODULE = "FormalConjectures.Arxiv.«1405.4535».DisjointGolombRulers"
UPSTREAM_FILE = Path("FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean")
UPSTREAM_DIGEST = "b391e4c027099bce5a993260b0618ea129843635a1a8d7908b56ebca09d23369"
TOOLCHAIN = "leanprover/lean4:v4.33.1"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINT_MODULES = (
    "EndpointBound", "EndpointReal", "EndpointSubsets", "EndpointSeven", "FourMarksInduction", "EndpointPacking",
)
ENDPOINT_THEOREMS = {
    "EightPatterns.exceptional_iff_template",
    "FourMarkProof.endpoint_bound",
    "FourMarkEndpoint.real_endpoint_bound",
    "FourMarkProof.endpoint_seven",
    *(f"FourMarkProof.EndpointPacking.{name}" for name in (
        "six_rulers", "pack_nine", "pack_twelve", "four_marks_sharp", "disjoint_golomb_rulers_four",
    )),
}
ORIGINAL_THEOREMS = {
    "EightPatterns.exceptional_iff_template",
    "FourMarkProof.four_marks_sharp",
    "FourMarkProof.disjoint_golomb_rulers_four",
}


def local_graph(sources, target):
    graph = {}

    def visit(name):
        if name in graph:
            return
        imports = set()
        for line in sources[name].read_text().splitlines():
            line = line.strip().removeprefix("public ")
            if line.startswith("import "):
                imports.update(module for module in line[7:].split() if module in sources)
        graph[name] = imports
        for module in imports:
            visit(module)

    visit(target)
    return graph


def check_axioms(output, expected):
    reported = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", output)
    actual = {name: {a.strip() for a in axioms.split(",")} for name, axioms in reported}
    if actual.keys() != expected or len(reported) != len(expected):
        raise RuntimeError(f"Unexpected axiom audit declarations: {sorted(actual)}")
    for name, axioms in actual.items():
        if not axioms <= ALLOWED_AXIOMS:
            raise RuntimeError(f"{name} depends on unexpected axioms: {axioms - ALLOWED_AXIOMS}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, help="Formal Conjectures checkout containing PR #8136")
    parser.add_argument("--route", choices=("endpoint", "original"), default="endpoint")
    parser.add_argument("--jobs", type=int, default=2, help="maximum concurrent Lean modules")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    checkout = args.checkout.resolve()
    if hashlib.sha256((checkout / UPSTREAM_FILE).read_bytes()).hexdigest() != UPSTREAM_DIGEST:
        parser.error("The problem file differs from the version checked at commit 52cf085f.")
    if (checkout / "lean-toolchain").read_text().strip() != TOOLCHAIN:
        parser.error(f"The checkout must use {TOOLCHAIN}.")
    subprocess.run(["lake", "--wfail", "build", UPSTREAM_MODULE], cwd=checkout, check=True)
    inherited = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=checkout, text=True).strip()
    paths = [str((checkout / p).resolve()) for p in inherited.split(os.pathsep) if p]
    prefix = subprocess.check_output(["lean", f"+{TOOLCHAIN}", "--print-prefix"], text=True).strip()
    lean = Path(prefix) / "bin/lean"
    checker = Path(prefix) / "bin/leanchecker"
    sources = {p.stem: p for p in (Path(__file__).resolve().parent / "sources").glob("*.lean")}
    target = "EndpointVerification" if args.route == "endpoint" else "Verification"
    graph = local_graph(sources, target)
    if args.route == "endpoint" and {"NinePoints", "TwelvePoints", "OverlapTable", "AffineOverlap"} & graph.keys():
        raise RuntimeError("The endpoint proof imports the earlier finite base-case route.")
    sorter = TopologicalSorter(graph)
    sorter.prepare()

    with tempfile.TemporaryDirectory(prefix="four-mark-proof-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *paths]))
        total = len(graph)

        def compile_module(name):
            source = sources[name]
            result = subprocess.run(
                [lean, "-j1", "-DwarningAsError=true", "-Dlinter.unusedVariables=false",
                 "-o", str(Path(tmp) / (name + ".olean")), source.name],
                cwd=source.parent, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            if result.returncode or name == target:
                print(result.stdout, end="", flush=True)
            result.check_returncode()
            if name == target:
                check_axioms(result.stdout, ENDPOINT_THEOREMS if args.route == "endpoint" else ORIGINAL_THEOREMS)

        finished = 0
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            pending = {}
            while sorter.is_active():
                for name in sorted(sorter.get_ready()):
                    pending[pool.submit(compile_module, name)] = name
                completed, _ = wait(pending, return_when=FIRST_COMPLETED)
                for future in completed:
                    name = pending.pop(future)
                    future.result()
                    sorter.done(name)
                    finished += 1
                    print(f"[{finished}/{total}] {name}", flush=True)

        modules = ENDPOINT_MODULES if args.route == "endpoint" else ("FourMarks",)
        for name in ("EightCharacterization", *modules):
            subprocess.run([checker, name], cwd=tmp, env=env, check=True)
            print(f"Kernel replay passed: {name}", flush=True)


if __name__ == "__main__":
    main()
