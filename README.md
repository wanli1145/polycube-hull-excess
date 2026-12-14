# Convex-hull excess and the missing cells of a polycube

**Research draft · 15 December 2026 · open for independent verification.**
The papers below present proposed proofs and separate exact computational checks. The drafts await independent review and have not been submitted to a journal. No claim of priority is made.

## Questions and results

Let $C$ be a finite nonempty face-connected set of lattice sites in $\mathbb Z^d$, $P=C+[0,1]^d$, $n=|C|$, and $B$ its smallest axis-parallel box. Write

$$D=\operatorname{vol}(\operatorname{conv} P)-n,\qquad H=\operatorname{vol}(B)-n.$$

1. **Stability.** In every direction at most $\lfloor 2D\rfloor$ layers are incomplete relative to $B$. Consequently $H\le\lfloor 2D\rfloor^d$. In dimension three the exponent is necessary even for large $D$.
2. **Small excess.** In dimension three, $n\ge5$ and $D=5/3$ imply $H=2$. This addresses [Sascha Kurz, §II.6, Conjectures for d = 3, item 2](https://arxiv.org/pdf/2612.18485v1#page=70). In particular the necessary condition for $m=10$ in item 1 follows as well. The [classification](SPECTRA.md) also gives the proposed necessary directions for $m=11,13$ when $n\ge7$, completing the list in item 1.
3. **Counting.** At fixed excess and dimension, translation classes have a [rational generating series](SPECTRA.md) in the side lengths and the number of missing cells.
4. **Reduction.** For arbitrary fixed $D$, deleting repeated full layers reduces the problem to boxes of side lengths at most $2\lfloor 2D\rfloor+1$, preserving $H,D$ but possibly changing $n$. The check for $m=10$ needs only lengths 2 and 3. The extension to $m=11,13$ uses lengths 2 through 4.

The paper **Three small convex-hull excesses of polycubes** gives geometric proofs for all three values without a computer search. Read the [14-page PDF](paper/direct.pdf), [LaTeX source](paper/direct.tex) or [web text](DIRECT.md). In the stated size ranges the proposed lists of possible numbers of missing cells are $\{2\}$ for $m=10$, $\{2,3,4\}$ for $m=11$ and $\{4,5\}$ for $m=13$. Here are the [precise size conditions](SPECTRA.md#2-application-in-dimension-three).

## Sharp bounds at corners

**Local ring update.** The [revised paper, §6](formal/corner-proof.pdf#page=8) and [explicit Lean statement](formal/LocalBound.lean) address the normalized inequality (15) and [Huneke–Smirnov–Validashti, Question 1.1](https://arxiv.org/pdf/1711.06951v2#page=1). For a Noetherian local ring of dimension $d>0$ and an ideal $I$ primary to its maximal ideal $\mathfrak m$, put $e(R)=e_R(\mathfrak m)$. The proposed bound is

$$
\prod_{i=0}^{d-1}\left((e_R(I)/e(R))^{1/d}+i\right)\le d!\,\ell_R(R/I).
$$

The statement derives existence of both multiplicity limits from the ring hypotheses. The [Lean guide](formal/) includes reproduction instructions, the sharp lattice estimate, quantitative stability and the [alternating projection inequality](formal/Main.lean) for monomial ideals in formal power series rings.

The original version of **Sharp lattice bounds for corner cuts and applications to multiplicity** is available as a [10-page PDF](paper/corners.pdf), [LaTeX source](paper/corners.tex) or [web text](CORNERS.md). It studies the case in which every axis has a full layer. This is automatic when all side lengths exceed $2D$. For $T=(d!(H-D))^{1/d}$ the proposed bound is

$$H\ge\binom{T+d-1}{d}.$$

Equality occurs for integer simplex cuts. The paper also gives a quantitative stability estimate and an application to multiplicity and colength in local rings. Its lattice quadrature targets [Ma–Smirnov, Conjecture 7.3.1](https://arxiv.org/pdf/2508.19893v2#page=94), and the length bound targets [Huneke–Smirnov–Validashti, Question 1.1](https://arxiv.org/pdf/1711.06951v2#page=1). Both applications await independent mathematical review.

## Relation to previous polycube work

See [the argument](PROOF.md) for the unbounded-size step. The terminology and the planar lattice calculation are closely related to [Kurz, pp. 62–65 of the PDF](https://arxiv.org/pdf/2612.18485v1#page=62). Kurz reports a search in nine specified boxes in [§II.13](https://arxiv.org/pdf/2612.18485v1#page=129). We include our own verification from scratch.

## Reproduction

Use Python 3.10+ with assertions enabled. No packages or downloaded data are needed.

~~~sh
python3 -B checks/staircase.py
python3 -B checks/kernels.py
python3 -B checks/spectra.py
python3 -B checks/runs.py
python3 -B checks/quadrature.py
~~~

For the original $m=10$ kernel check the sides are sorted. We restrict to face-connected configurations spanning the stated box with at least five cells, at least two holes, and at most two incomplete layers on each axis. Reflections and permutations of equal axes preserve all quantities. The counts below exclude permutations of unequal axes.

| Box | Labelled configurations | Symmetry orbits | Orbits with $6D=10$ | Violations |
|---|---:|---:|---:|---:|
| 2 × 2 × 2 | 76 | 5 | 2 | 0 |
| 2 × 2 × 3 | 486 | 51 | 5 | 0 |
| 2 × 3 × 3 | 1890 | 162 | 5 | 0 |
| 3 × 3 × 3 | 5731 | 204 | 4 | 0 |

The scripts use integer supporting planes and exact fractions. They check the finite claims only. The reduction and general bounds require mathematical review.

The quadrature script checks exact descent weights in dimensions 1 through 8, the two Stirling transforms and seven examples. These tests provide arithmetic checks of the formulas only.

The extension has a separate search with different filters. It retains 580 labelled configurations in 47 orbits. To reproduce the optional cross-check, compile the C++17 checker and pipe its full output into the independent incremental hull checker. Both use integer arithmetic and compare every occupancy mask, axis flag and volume, without quotienting by symmetries.

~~~sh
c++ -std=c++17 -O2 checks/corners.cpp -o /tmp/polycube-corners
/tmp/polycube-corners | python3 -B checks/compare.py
/tmp/polycube-corners | python3 -B checks/structure.py
~~~

For the 208 labelled target cores in that search, the structural test checks the missing-cell counts and the four-hole domino conclusion at 1,584 instances including expansions. It uses zero to four additional copies in each allowed direction. These examples do not replace the general argument.

## Provenance

AI-assisted work in progress. The coordinating researcher selected the topic and requested parallel exploration. OpenAI Codex and its parallel agents developed the arguments and verification code. Qoder reviewed the choice of a counting approach, questions of uniqueness and a separate manual proof attempt. Its suggestions were checked selectively. This repository does not attest to independent human verification, formal verification or journal acceptance. Corrections and counterexamples are welcome.
