# Sharp thresholds for disjoint four-mark Golomb rulers

How many marks guarantee two disjoint four-mark Golomb rulers, however the marks are spaced? Nine suffice. Eight consecutive integers can fail. For three rulers the sharp answer is twelve, and from this point on every available mark can be used. These thresholds resolve the four-mark case of the conjecture of Xiu, Fan and Liang. [Original conjecture](https://arxiv.org/abs/1405.4535) · [Four-mark manuscript, Theorem 1](https://github.com/derekste/formal-conjectures/blob/b04f428c445529dc9c7600d5d487358bd8903c87/proofs/four-mark-golomb-rulers/FOUR_MARK_RESULT.md)

## The theorem

A four-mark ruler is a set of four numbers whose six positive pairwise differences are distinct. Two rulers in a family may use the same distance, but each mark belongs to at most one ruler. The compared theorem `four_mark_golomb_rulers_sharp` determines the least positive integer $N$ such that the interval $\{1,\dots,N\}$ contains $I$ disjoint four-mark rulers. It proves that **every** set of $N$ natural numbers contains such a family, including sets containing zero. [Challenge statement](Challenge.lean) · [Proof](Solution.lean)

| Number of rulers $I$ | Sharp threshold $N$ | What every such host contains |
| --- | --- | --- |
| $1$ | $7$ | One four-mark ruler |
| $2$ | $9$ | Two disjoint four-mark rulers |
| $I\ge 3$ | $4I$ | A partition into $I$ four-mark rulers |

The statement expresses the ruler condition using sums. An equality $a+c=b+d$ among marks of the same ruler forces the unordered pairs of summands to agree, including multiplicities. Rearranging the equality gives the equivalent distinct-differences condition. The manuscript proves its threshold for real marks. The Lean declaration uses `Finset ℕ` and fixes the number of marks per ruler at four. [Formal Conjectures statement for general ruler size](https://github.com/derekste/formal-conjectures/blob/52cf085f713a43e1cb7c7762758b23a751d1877b/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean)

## Why nine and twelve suffice

The proof uses the fact that every eight-point set failing to split into two rulers is a translated, positively scaled copy of one of thirteen templates. Reflection groups these into seven shapes. In a host of at most twelve marks, at most five exceptional eight-subsets can share its two endpoints. On nine marks, deleting each of the seven interior marks gives seven distinct eight-subsets sharing both endpoints. At least one splits. [Reduction to thirteen templates](FourMark/Proof/EightPatterns.lean) · [Endpoint bound](FourMark/Proof/EndpointSubsets.lean)

On twelve marks, each seven-subset of the ten interior marks contains a ruler. There are $\binom{10}{7}=120$ such subsets and each ruler lies in $\binom{6}{3}=20$ of them, so there are at least six interior rulers. Removing each one leaves a different eight-subset with the original endpoints. At most five fail to split. The resulting partition into three rulers starts the induction. To pass from $I$ to $I+1$, choose a ruler from any seven of the $4(I+1)$ marks and partition the remaining $4I$. [Packing proof](FourMark/Proof/EndpointPacking.lean)

## Earlier work and scope

Kløve and Shearer studied interval hosts. The Sidon–Ramsey value $\mathrm{SR}(2)=8$ already excludes a split of eight consecutive marks. An earlier working report on Erdős problem 1088 proved the seven-point case on a real line. Xu, Xiu, Fan and Liang proved the removal recurrence. An application of Daykin and Häggkvist’s matching theorem also gives the arbitrary-host partition for $I\ge 20$. The contribution here is the sharp arbitrary-host nine- and twelve-point cases using the complete eight-point classification. Section 4 of the manuscript compares these results with the earlier bounded enumeration of eight-point sets. [Manuscript and references, §4](https://github.com/derekste/formal-conjectures/blob/b04f428c445529dc9c7600d5d487358bd8903c87/proofs/four-mark-golomb-rulers/FOUR_MARK_RESULT.md#4-earlier-work) · [Removal recurrence](https://arxiv.org/html/2409.14409v1#S2.SS3) · [Seven-point result](https://erdosproblemaday.com/report/1088)

## Checking the proof

The standalone project contains the proof, including its finite linear-arithmetic certificates. The Challenge imports Mathlib and states the result in full. The Solution obtains that statement from `FourMarkProof.EndpointPacking.four_marks_sharp`. The earlier proof was checked with Lean 4.33.1. This port uses the toolchain and dependency revisions committed here. [Earlier verification record](https://github.com/derekste/formal-conjectures/blob/b04f428c445529dc9c7600d5d487358bd8903c87/proofs/four-mark-golomb-rulers/lean/VERIFICATION.txt) · [Toolchain](lean-toolchain) · [Dependency manifest](lake-manifest.json)

From the repository root, fetch the Mathlib cache and build both modules. The final command runs the bundled Comparator on Linux with `bwrap` available. [Comparator configuration](comparator.json)

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

Derek Steinkamp maintains the proof. AI assistance contributed to the mathematical argument, the Lean formalization, and this port. The proof certificates encode finite cases that Lean checks. The manuscript gives a separate residue-class argument for the eight-point classification. [Public account of the work](https://github.com/google-deepmind/formal-conjectures/pull/8136#issuecomment-7247061516) · [Provenance and review record](formalization.yaml)
