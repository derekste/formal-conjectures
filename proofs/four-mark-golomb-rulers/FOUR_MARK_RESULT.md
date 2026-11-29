# Four-mark disjoint Golomb rulers

A **Golomb ruler** is a finite set of real numbers in which all positive differences between pairs of marks are distinct. Write $H(I,J)$ for the smallest $N$ such that $\{1,\ldots,N\}$ contains $I$ pairwise disjoint $J$-mark rulers. The disjoint Golomb ruler conjecture asks whether every set of $H(I,J)$ positive integers contains such a family. Distances may be reused by different rulers. [Xiu, Fan and Liang, Conjecture 1](https://arxiv.org/abs/1405.4535) · [Xu, Xiu, Fan and Liang, §2.1](https://arxiv.org/html/2409.14409v1#S2.SS1)

**Theorem 1 (four-mark threshold).** For every positive integer $I$,
$$
 H(I,4)=
 \begin{cases}
 7 & I=1,\\
 9 & I=2,\\
 4I & I\ge 3.
 \end{cases}
$$
Every set of $H(I,4)$ distinct real numbers contains $I$ pairwise disjoint four-mark rulers. In particular this proves the case $J=4$ of the conjecture for positive integers.

The finite obstruction occurs at eight marks. Call an eight-point set *exceptional* if it cannot be partitioned into two four-mark rulers. A **gap word** gives successive differences from left to right, one digit per gap. For instance, $1221113$ represents the set $\{0,1,3,5,6,7,8,11\}$. Its primitive span is the sum of its digits, here $11$.

**Theorem 2 (eight-point classification).** Up to translation, positive scaling and reflection, the exceptional real eight-point sets are exactly the following seven. Keeping orientations distinct gives thirteen templates. Only the first word equals its reversal.

| Gap word | Primitive span | Gap word | Primitive span |
|---|---:|---|---:|
| $1111111$ | 7 | $2211114$ | 12 |
| $1111121$ | 8 | $2211222$ | 12 |
| $1211112$ | 9 | $2211242$ | 14 |
| $1221113$ | 11 | | |

We are unaware of an earlier proof that every nine distinct integers contain two disjoint four-mark rulers, that every twelve split into three, or that the eight-point exceptions in Theorem 2 are exhaustive. Section 4 describes the earlier results for intervals, for seven arbitrary points, and for large families of rulers.

## 1. From the classification to the sharp thresholds

**Endpoint lemma.** Suppose a set of at most twelve distinct real marks has endpoints $u<v$. At most five exceptional eight-subsets contain both $u$ and $v$.

*Proof.* Normalize $u,v$ to $0,1$. A template of primitive span $d$ has a unique placement with those endpoints, on the grid $G_d=\{k/d:0\le k\le d,\ k\in\mathbb Z\}$. Counting the orientations in Theorem 2 gives

| Span $d$ | 7 | 8 | 9 | 11 | 12 | 14 |
|---|---:|---:|---:|---:|---:|---:|
| Templates | 1 | 2 | 2 | 2 | 4 | 2 |

Two eight-subsets share at least $8+8-12=4$ marks. Since $|G_d\cap G_e|=\gcd(d,e)+1$, distinct spans occurring together must have gcd at least three. The only possible pairs are $(7,14)$, $(8,12)$ and $(9,12)$. No three spans can occur together.

A single span gives at most four subsets, and spans 7 and 14 together give at most three. For either of the other pairs, six subsets would require at least two different templates on each grid. Their union on each grid would contain at least nine marks. Those grids share at most five marks, giving at least $9+9-5=13$ marks in the host. This proves the bound.

**Seven marks.** List them as $x_1<\cdots<x_7$ and append $x_7+1+14(x_2-x_1)$. Every exceptional template has total span at most 14 times its first gap, since its primitive span is at most 14 and its first primitive gap is at least 1. The extended set exceeds this ratio and therefore splits. One ruler avoids the new mark.

**Nine marks.** The seven deletions of an interior mark give distinct eight-subsets containing both endpoints. At least one splits by the endpoint lemma.

**Twelve marks.** Among the ten interior marks there are at least six distinct rulers. Indeed, each of the $\binom{10}{7}=120$ seven-subsets contains a ruler, while a given four-mark ruler occurs in just $\binom{6}{3}=20$ of these subsets. Deleting each such ruler leaves a different eight-subset containing both endpoints. At most five are exceptional. Choose a deletion whose complement splits to obtain all three rulers.

**Induction and sharpness.** The twelve-point case starts the induction at $I=3$. Given $4(I+1)$ marks, take a ruler from any seven. The induction hypothesis partitions the remaining $4I$ marks into $I$ rulers. For sharpness, six consecutive integers have only five positive distances, eight consecutive integers are exceptional, and $I$ disjoint rulers always need $4I$ marks. Applying the upper bounds to the interval $\{1,\ldots,N\}$ proves Theorem 1. The removal step is the four-mark instance of the recurrence for arbitrary hosts in [Xu et al., Theorem 1](https://arxiv.org/html/2409.14409v1#S2.SS3).

## 2. Classifying exceptional eight-sets

We first work with integer marks. Translate and divide by the gcd of their differences so that at least two residues modulo three occur. Call a triple *progressive* if it is a three-term arithmetic progression. A quartet fails to be a ruler precisely when it contains a progressive triple or two disjoint pairs with equal sums. These are the two possibilities for a repeated distance, according as the two pairs share a mark or have four different marks.

We use two consequences. A triple of one residue and a singleton of another form a ruler whenever the triple is nonprogressive. Two pairs of different residues form a ruler when their within-class lengths differ. Indeed, a progression modulo three either uses all three colors or is monochromatic. In the second pattern an equal-sum identity must use one mark of each color on either side, which is equivalent to equality of the within-class lengths.

For a fixed nonprogressive triple $T$, its forbidden new fourth marks are the pair midpoints, the six ordered reflections $2x-y$, and the three values $x+y-z$ using three distinct members of $T$. This gives a direct test for the small tables below.

### Three occupied residues

The following counts handle three of the five possible class-size patterns.

- For $(6,1,1)$, divide the six marks into two nonprogressive triples and give each a singleton. Of the ten divisions, at most six contain a progression, since the six marks in order can center at most $0,1,2,2,1,0$ progressions.
- For $(5,2,1)$, put a pair selected from the five with the two-mark class. Of ten possible choices, at most four have the forbidden length and at most four leave a progressive triple, by the same midpoint count on five marks.
- For $(4,2,2)$, the extreme pair and interior pair of the four have different lengths. If the two minor pairs have different lengths as well, one of the two assignments works. If both have length $d$, each length-$d$ edge in the four-set rules out only its own perfect matching. Three such edges force a four-term progression of step $d$, which can be divided into two pairs of length $2d$.

Only $(3,3,2)$ and $(4,3,1)$ remain. In the tables a four-digit entry gives the indices, starting at zero, of one ruler in the **sorted eight-set**. Its complement is the second ruler. A seven-digit entry gives a candidate gap word up to reflection. Entries can be checked by taking the six absolute differences within each proposed ruler or by sorting the set and dividing its gaps by their common scale.

### Two triples and a pair

Write the classes as $A,B,J$. If one triple is nonprogressive, give it a mark from the other triple, leaving a pair with length different from the gap of $J$. Such a pair exists among any three distinct marks. Thus both triples must be progressions. Interchange them so that $A$ has the smaller step. Translate and scale to write
$$
 A=a+\{-1,0,1\},\qquad B=b+r\{-1,0,1\},\qquad J=\{0,h\},
 \qquad r\ge1,\quad h>0.
$$
All residue constraints refer to the original integer coordinates. Try $a+i,b+rj$ with $J$ for $i,j\in\{-1,0,1\}$. Call the cell *usable* when the complementary pairs have different lengths. In a usable cell failure requires at least one of
$$
 p=i+rj\in X,\qquad q=2i-rj\in Y,\qquad s=2rj-i\in Z,
$$
where
$$
 Y=J-(2a-b),\qquad Z=J-(2b-a),\qquad X=Y+Z=\{-a-b,h-a-b,2h-a-b\}.
$$
Indeed a progression on the chosen side needs both $a+i,b+rj$ and a member of $J$. A disjoint-pair equal sum must equate $(a+i)+(b+rj)$ to the sum of the members of $J$.

For $r\notin\{1,2,4\}$ all nine cells are usable. Each of the seven values in the three tests rules out at most one, since nonzero differences between grid indices have magnitudes 1 or 2. For $r=4$ all cells are still usable. Only the two $q$ tests can hit two cells apiece, so both must if every cell fails. The repeated $q$ values force $Y=\{-2,2\}$, hence $h=4$. On the remaining five cells the $p$ values are $-4,-3,0,3,4$. All three members of $X$, spaced four apart, must occur among them. Thus $X=\{-4,0,4\}$ and $Z=Y$, which would give $a=b$ in different residue classes.

**Ratio two.** The three diagonal cells have $q=0$ and $p=s\in\{-3,0,3\}$. Four further cells are usable. At $p=-1$ their $(q,s)$ are $(-2,1),(4,-5)$, and at $p=1$ they are the negatives of these two pairs. Suppose $0\notin Y$. Covering the diagonal requires $h\in\{3/2,3,6\}$, since two of its three values must belong to the same one of $X,Z$. If both sets hit the diagonal, both are contained in $(3/2)\mathbb Z$. Neither covers a $p$ or $s$ in the four other cells, and $Y$ cannot cover their four distinct $q$ values. If $Z$ misses the diagonal, $X=\{-3,0,3\}$ and $h=3$. Then $Y$ covers at most one of the four even $q$ values and $Z$ at most two cells. In either case a cell works.

Hence $2a-b$ must belong to $J$. Choose that mark as origin, reflecting if necessary to keep $h>0$. With $x=3a$ we have $b=2a$, $Y=\{0,h\}$, $Z=\{-x,h-x\}$ and $X=\{-x,h-x,2h-x\}$. If $X$ covers neither sign of $p=\pm1$, $Y,Z$ cover at most three of the four other cells. Covering both signs forces $h=1$ or $2$. If $X$ covers just one, blocking the other two cells requires $h=2$ or $4$ to hit a positive $q$, or $h=6$ to hit both $s$ values. Thus put $x=kh\pm1$ for $k=0,1,2$ in the four offset pairs above. The surviving parameter values and outcomes are

| $h$ | Values of $x$, in order | Outcomes, in the same order |
|---:|---|---|
| 1 | 1 | $2211114$ |
| 2 | 1, 3 | $2211222$, repeated mark |
| 4 | $-1$, 3 | $0346$, repeated mark |
| 6 | 1, 5 | $0236$, $0136$ |

For example, $h=x=1$ gives the sorted marks $-4,-2,0,1,2,3,4,8$ after multiplication by three, hence the gaps $2211114$.

**Equal steps.** The four usable cells have $(q,s)=(-2,1),(1,-2)$ at $p=-1$, and their negatives at $p=1$. If $-1,1\in X$, then $h=1$ or $2$. When $h=1$ we have $a+b=1$. When $h=2$ the sum is 1 or 3, and reflection about $h/2$ permits us to take 1. Exchange the triples so $t=b-a>0$. The denominator of $t$ in lowest terms is divisible by three, because in the original coordinates the step was divisible by three and the centers had different residues.

Translate $a$ to zero, double the coordinates and put $k=2h-1$. Try
$$
 \{-2,2t-2,2t,t+k\},\qquad \{0,2,2t+2,t-1\}.
$$
The signed differences are $2t,2t+2,t+k+2,2,k+2-t,k-t$ and $2,2t+2,t-1,2t,t-3,-t-3$, respectively. Compare entries up to sign. For $k=1,3$ no pair agrees identically. The denominator restriction forces a slope difference of three after signing. The positive possibilities are $(h,t)=(1,1/3),(2,1/3),(2,5/3)$, with respective outcomes $1111111$, $0256$, $1221113$.

If $X$ misses a sign, reflect so it misses $-1$. Blocking both permutations of $Q=\{-2,1\}$ requires $Y=Q$, $Z=Q$, or a common member $v\in Q$ of $Y,Z$. Exchange the progressions when needed. If $Y=Q$, then $h=3$. For $1\notin X$ the opposite two cells require $Z=\{-1,2\}$. For $1\in X$, $Z$ contains 0 or 3. If $Y,Z$ instead share $v$, they are distinct because $a\ne b$ and, up to exchange, equal $\{v-h,v\},\{v,v+h\}$. They cannot also cover both permutations of $\{-1,2\}$ since their only common point lies outside that pair and neither contains the pair. Thus $1\in X=\{2v-h,2v,2v+h\}$ and $h=|1-2v|$. The six remaining choices follow. Recover the centers from $3a=-2\min Y-\min Z$, $3b=-\min Y-2\min Z$.

| $h$ | $\min Y$ | $\min Z$ | Outcome |
|---:|---:|---:|---|
| 3 | $-2$ | $-1$ | $0145$ |
| 3 | $-2$ | $-3$ | $0346$ |
| 3 | $-2$ | $0$ | $0156$ |
| 3 | $-2$ | $3$ | $0246$ |
| 5 | $-7$ | $-2$ | $0234$ |
| 1 | $0$ | $1$ | $1111121$ |

The two-triple pattern therefore leaves five candidate shapes.

### Four marks, three marks, and a singleton

Translate the singleton to zero and call the two other classes $P,T$ in decreasing order of size. If $T$ is nonprogressive, put it with a mark of $P$ whose removal leaves a nonprogressive triple. Such a mark exists because a four-set has at most two progressive triples. Suppose then that $T=\{b-d,b,b+d\}$. Call $p\in P$ *removable* when $P\setminus\{p\}$ is nonprogressive. At least two marks are removable, since each interior mark of a four-set can center at most one progression.

For removable $p$, put $0,p$ with two members of $T$. The complement is a ruler. The two chosen marks must avoid $N(p)=\{-p,p/2,2p\}$ and have sum different from $p$. If $N(p)$ misses $T$, the three different pair sums give a working choice. If it meets $T$ just at $t$, failure requires $p=3b-t$, the sum of the remaining marks. Combining this with $p=-t,t/2,2t$ gives respectively $b=0$, $p=b$, or $p=2b$. Only the last permits distinct marks. In a failing host, therefore, each removable $p$ is either $2b$ or has at least two partners from $N(p)$ in $T$.

Since there are at least two removable marks, choose one with two partners and scale it to 2. Now $T$ contains two of $-2,1,4$. For a pair $u,v$ its third mark must be $2u-v,(u+v)/2$, or $2v-u$. Completing the three possible pairs and then reflecting and scaling to step three with positive center gives
$$
 T=b+\{-3,0,3\},\qquad b\in\{1,2,4,5\}.
$$
The first scaling factor was 2 divided by an integer with nonzero residue, and the remaining factors are signed powers of two. All coordinates still have well-defined residues modulo three, up to exchanging colors. From each $T$ read off
$$
 R=\{2b\}\ \cup\!\!\bigcup_{t\ne t'\in T}
  \bigl(\{-t,t/2,2t\}\cap\{-t',t'/2,2t'\}\bigr).
$$
Every removable mark belongs to $R$.

| $b$ | $R$ |
|---:|---|
| 1 | $-4,-1,2$ |
| 2 | $-2,1,4$ |
| 4 | $2,8$ |
| 5 | $4,10$ |

If $|R|=3$ and $R\subset P$, write $P=R\cup\{w\}$. For $b=1$ the seven known marks are $K=\{0,\pm1,\pm2,\pm4\}$. The triple $(-4,0,1)$ and its reflection both have ruler complements in $K$. The forbidden fourth marks for that triple outside $K$ are $-9,-8,-5,-3,-3/2,1/2,5,6$. The intersection with their negatives is $\{-5,5\}$, and only 5 has the residue of $R$. This gives the candidate $1211112$. For $b=2$ the seven marks are $-2,-1,0,1,2,4,5$. The triple $(-1,1,2)$ has a ruler complement and its forbidden extensions outside these marks are $-4,-3,1/2,3/2,3$. None has the residue of $R$.

In the other cases $P$ has exactly two removable marks. Indeed, four are impossible because $|R|\le3$, and three would be the members of its sole progressive triple and give $R\subset P$ as above. Thus $P$ consists of two progressive triples sharing a pair. Normalize their shared pair to $0,1$. Their possible third marks are $-1,1/2,2$, so $P$ is a four-term progression or an affine copy of $\{0,1,2,4\}$. For removable marks $p<q$, the three possible sets are
$$
 \{2p-q,p,q,2q-p\},\qquad
 \{p,(p+q)/2,q,2q-p\},\qquad
 \{p,(p+q)/2,q,2p-q\}.
$$
For the two-element rows of $R$ take the three formulas in the order displayed. For the three-element rows try the lower pair, the two extremes, and the upper pair of $R$, in that order. In each case precisely one formula omits the third member of $R$. Combining the resulting $P$ with $T$ and zero gives the following checks.

| $b$ | First choice | Second choice | Third choice |
|---:|---|---|---|
| 1 | $0256$ | $0256$ | $2211242$ |
| 2 | $0256$ | $0237$ | $0256$ |
| 4 | $0156$ | $0256$ | $0156$ |
| 5 | $0256$ | $0237$ | $0156$ |

Together the two three-color cases give the seven candidate shapes of Theorem 2.

### Two occupied residues

For $6+2$, split the six into nonprogressive triples and give one of the other marks to each. For $5+3$, take a nonprogressive triple from the five. From the other class choose a pair with a distance different from that of the two remaining marks of the five. These two pairs form one ruler and the triple with the leftover mark forms the other. For $4+4$, take a nonprogressive triple from each class and exchange the leftover singletons.

For $7+1$, separately translate and divide the seven marks by the gcd of their differences. At least two classes occur. Add a new integer in a residue class that gives all three classes. Only finitely many choices of this integer can produce an exceptional eight-set. Indeed, the three-color analysis has already given a finite list, and assigning two fixed marks of the seven to two positions in a given template determines its translation and scale. Use one of the infinitely many other choices. Delete the new mark from the resulting packing and undo the normalization of the seven. This leaves a ruler and a nonprogressive triple. The original singleton extends that triple because it is in a different residue class from all seven original marks.

### Real marks

We have proved the upper bound on the list for all integer sets, hence also for all rational sets by clearing denominators. Normalize the endpoints of a failing real eight-set to 0 and 1. In each of the 35 complementary partitions choose a repeated distance in one of its quartets. With the marks listed in increasing order, these equalities and the fixed endpoints are rational linear equations. Their solution space has dense rational points by Gaussian elimination. Choose rational solutions tending to the given one and preserving the strict order. Each solution still fails all 35 partitions and hence has a candidate shape. With endpoints fixed at 0 and 1 there are only finitely many possible placements. Their limit is one of them.

### Verification that each candidate is exceptional

Each of the seven shapes has a realization containing $C=\{0,1,2,3,5\}$. Among marks of $C$ there are at most five positive distances, so no four of them form a ruler. A packing must therefore put three members of $C$ with one outsider $x$. Write $ab$ for the leftover core pair and $y,z$ for the other outsiders. Testing the triples of $C$ by the midpoint, reflection and pair-sum conditions above gives the complete list of choices for $ab$ at the nine relevant values of $x$.

| $x$ | Possible pairs $ab$ | $x$ | Possible pairs $ab$ |
|---:|---|---:|---|
| $-3$ | $01$ | $4$ | none |
| $-2$ | $01,23$ | $6$ | $13$ |
| $-1$ | $12$ | $7$ | $03,15,23,25$ |
| $3/2$ | $01,13,23$ | $8$ | $15,23,25$ |
| $5/2$ | $03,25$ | | |

For each possible pair $a<b$, discard it if $y$ or $z$ equals $2a-b,(a+b)/2,2b-a$, or if $y+z=a+b$ or $|y-z|=b-a$. Each condition exhibits a repeated distance in the complementary quartet. The second column below realizes the indicated gap word by adjoining its entries to $C$. The third lists all quartets still to test.

| Gap word | Three outsiders | Remaining quartets |
|---|---|---|
| $1111111$ | $-1,4,6$ | $\{1,2,4,6\}$ |
| $1111121$ | $-3,-2,4$ | $\{-2,0,1,4\}$ |
| $2211222$ | $-1,3/2,4$ | none |
| $1211112$ | $-3,-1,6$ | none |
| $2211114$ | $-1,3/2,5/2$ | none |
| $2211242$ | $-1,3/2,6$ | none |
| $1221113$ | $-3,7,8$ | $\{-3,2,3,7\}$, $\{-3,2,5,7\}$ |

The first two surviving quartets contain respectively the progressions $2,4,6$ and $-2,1,4$. Both in the last row contain $-3,2,7$. Thus every possible packing fails. This proves Theorem 2. Since each exceptional shape contains a copy of $C$, it also follows that **every eight-point real set without a four-term arithmetic progression splits into two rulers**.

## 3. Lean verification

Lean 4.33.1 verifies the positive-integer instance using the definitions at commit `52cf085f` of PR #8136. [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/52cf085f713a43e1cb7c7762758b23a751d1877b/FormalConjectures/Arxiv/1405.4535/DisjointGolombRulers.lean)

The final declaration is `FourMarkProof.EndpointPacking.disjoint_golomb_rulers_four`.

For integer marks, Lean independently verifies Theorem 2 using linear-arithmetic certificates. The endpoint proof then puts the thirteen templates on a common grid of length 5,544, checks their spans and grid intersections, and proves the bound of five by inclusion–exclusion. It derives the seven-, nine-, and twelve-mark cases by the arguments of §1, including the $120/20$ incidence count, and applies induction. For real marks the formal development also verifies the bound of five for affine copies of the thirteen templates. The passage from arbitrary exceptional real sets to those templates is proved in §2.

## 4. Earlier work

**Intervals.** The interval thresholds $H(I,4)$ were already known. Xiu, Fan and Liang credit Kløve with determining, for each $J\le6$, the least $I$ from which intervals of $IJ$ marks always suffice. Shearer subsequently extended the interval tables. The known Sidon–Ramsey number $\mathrm{SR}(2)=8$ shows why eight consecutive integers appear in Theorem 2. They admit no partition into two Sidon sets, even when the parts may have different sizes. [Xiu, Fan and Liang, p. 2](https://arxiv.org/pdf/1405.4535#page=2) · [Kløve (1990)](https://doi.org/10.1109/18.50389) · [Shearer (1998)](https://research.ibm.com/publications/some-new-disjoint-golomb-rulers) · [Espinosa-García and Pellicer, Table 2](https://arxiv.org/pdf/2309.08553#page=2)

**Seven points and the removal step.** A July 2026 working report on Erdős problem 1088 gives a computer-assisted proof that any seven distinct real points on a line contain four with all six distances distinct. In its notation, $f_1(4)=7$. For arbitrary sets of positive integers, let $Y(I,J)$ be the least size guaranteeing $I$ disjoint $J$-mark rulers. Xiu, Fan and Liang stated the recurrence $Y(I+1,J)\le Y(I,J)+J$, later proved as Theorem 1 by Xu, Xiu, Fan and Liang. Starting from the seven-point theorem gives only the upper bound $Y(2,4)\le11$. Even the sharp nine-point theorem yields only $Y(3,4)\le13$ by this recurrence. The twelve-point partition in §1 reaches the counting lower bound, so the recurrence gives the sharp result for every $I\ge3$. [Erdős Problem a Day, report 1088, §2](https://erdosproblemaday.com/report/1088) · [Xiu, Fan and Liang, §II.C](https://arxiv.org/pdf/1405.4535#page=3) · [Xu et al., Theorem 1](https://arxiv.org/html/2409.14409v1#S2.SS3)

**Eight-point computations.** A September 2026 Sidon–Ramsey computation tested every eight-element subset of $\{0,\ldots,11\}$ for a partition into two four-mark rulers. Of the 495 sets, 21 fail to split. Grouping them by the gap words of Theorem 2 gives five copies of $1111111$, eight of $1111121$, six of $1211112$ and two of $1221113$, counting both orientations. This grouping is our enumeration of the domain tested. The other three shapes have primitive spans 12, 12 and 14, so none has an integer placement in that range. [September 10 enumeration and checks](https://github.com/helgithorskarp/math_results/blob/1042bc855e63bb8eaab9f10c5ed3469e34981779/sidon_ramsey_8/p84_exclusion/reproduce.py#L65-L97)

**Large families.** We can also deduce the arbitrary-set partition for $I\ge20$ from Daykin and Häggkvist’s 1981 matching theorem. Divide the $4I$ sorted real marks into four consecutive blocks of $I$. Regard each four-mark ruler meeting all four blocks as an edge of a four-partite hypergraph. A choice $a<b<c<d$ fails exactly when one of its four triples is an arithmetic progression or if $a+d=b+c$. Through a fixed mark, each of these five equations excludes at most $I^2$ choices. Indeed, we may fix two further marks and solve for a remaining coordinate with nonzero coefficient. The minimum vertex degree is therefore at least $I^3-5I^2$, which exceeds the perfect-matching threshold $3(I^3-1)/4$ for every $I\ge20$. The matching partitions the marks into rulers. [Daykin and Häggkvist, Theorem 1, p. 104](https://doi.org/10.1017/S0004972700006924)
