# Replaying the four-mark disjoint Golomb ruler proof

The manuscript proves the sharp four-mark thresholds for real hosts. The Lean development verifies the positive-integer statement in Formal Conjectures PR #8136. The pinned PR commit is `52cf085f713a43e1cb7c7762758b23a751d1877b`, with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. [Manuscript](../FOUR_MARK_RESULT.md) · [PR statement](https://github.com/google-deepmind/formal-conjectures/blob/52cf085f713a43e1cb7c7762758b23a751d1877b/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean)

## Proof structure

- [EightCharacterization.lean](sources/EightCharacterization.lean) proves the exact classification for increasing natural marks with the thirteen oriented rows in [EightPatternsData.lean](sources/EightPatternsData.lean). The Lean proof uses finite linear-arithmetic certificates. The manuscript supplies the residue-class proof and its tables.
- [EndpointBound.lean](sources/EndpointBound.lean) realizes the thirteen templates on an integer grid of length 5,544. It checks the span inventory and the intersection counts, then proves the bound of five by inclusion–exclusion. [EndpointSubsets.lean](sources/EndpointSubsets.lean) transports the bound to arbitrary exceptional natural-number subsets sharing the endpoints of a host of size at most twelve. [EndpointReal.lean](sources/EndpointReal.lean) proves the same bound for real hosts whose subsets are positive affine copies of the listed templates.
- [EndpointSeven.lean](sources/EndpointSeven.lean) adds a mark beyond every possible template span. [EndpointPacking.lean](sources/EndpointPacking.lean) proves the nine-mark case by deleting interior points. For twelve marks it counts incidences of four-mark rulers with seven-subsets of the ten interior marks. The six resulting choices exceed the endpoint bound.
- [FourMarksInduction.lean](sources/FourMarksInduction.lean) supplies induction, the capacity bound, and sharpness. The final theorem is `FourMarkProof.EndpointPacking.disjoint_golomb_rulers_four`. [EndpointVerification.lean](sources/EndpointVerification.lean) prints its statement, the component theorems, and their axioms.

## Clean replay

Obtain the target checkout with Git. The following commands create a new checkout called `formal-conjectures`.

```sh
git clone https://github.com/google-deepmind/formal-conjectures.git formal-conjectures
git -C formal-conjectures fetch origin pull/8136/head
git -C formal-conjectures switch --detach 52cf085f713a43e1cb7c7762758b23a751d1877b
(cd formal-conjectures && lake exe cache get)
```

From this proof's `lean` directory, run the following with Python 3.9 or later and Elan installed.

```sh
python3 verify.py /absolute/path/to/formal-conjectures
```

The default route is `endpoint`. The verifier checks the problem file digest and toolchain, builds the pinned upstream module, elaborates the local dependency closure in a fresh temporary directory, checks the explicitly named declarations for unexpected axioms, and replays the principal modules with Lean's kernel checker. The local temporary directory is removed on exit. Lake uses the supplied checkout's normal package and build directories. `--jobs 1` runs local elaboration sequentially. The optional `--route original` replays the earlier proof via a nine-point extension and a finite table of twelve-point unions.

The archive includes the printed theorem types, the nine axiom audits, and the successful kernel replay results. To check the shipped files on macOS, run `shasum -a 256 -c SHA256SUMS` in this directory. [Recorded endpoint verification](VERIFICATION.txt) · [Source checksums](SHA256SUMS)
