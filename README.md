# Convex-hull excess and the missing cells of a polycube

**Research draft · 14 December 2026 · open for independent verification.**
This is a proposed proof with a small exact computational check. It has not been peer reviewed or submitted to a journal. No claim of priority is made.

## Questions and results

Let $C$ be a finite nonempty face-connected set of lattice sites in $\mathbb Z^d$, $P=C+[0,1]^d$, $n=|C|$, and $B$ its smallest axis-parallel box. Write

$$D=\operatorname{vol}(\operatorname{conv} P)-n,\qquad H=\operatorname{vol}(B)-n.$$

1. **Stability.** In every direction at most $\lfloor 2D\rfloor$ layers are incomplete relative to $B$. Consequently $H\le\lfloor 2D\rfloor^d$. In dimension three the exponent is necessary even for large $D$.
2. **Small excess.** In dimension three, $n\ge5$ and $D=5/3$ imply $H=2$. This addresses [Sascha Kurz, §II.6, Conjectures for d = 3, item 2](https://arxiv.org/pdf/2612.18485v1#page=70). In particular the necessary condition for $m=10$ in item 1 follows as well. We make no claim here for $m=11,13$.
3. **Reduction.** For arbitrary fixed $D$, deleting repeated full layers reduces the problem to boxes of side lengths at most $2\lfloor 2D\rfloor+1$, preserving $H,D$ but possibly changing $n$. For the specific question above we need only lengths 2 and 3.

See [the argument](PROOF.md) for the unbounded-size step. The terminology and the planar lattice calculation are closely related to [Kurz, pp. 62–65 of the PDF](https://arxiv.org/pdf/2612.18485v1#page=62). Kurz reports a search in nine specified boxes in [§II.13](https://arxiv.org/pdf/2612.18485v1#page=129). We include our own verification from scratch.

## Reproduction

Use Python 3.9+ with assertions enabled. No packages or downloaded data are needed.

~~~sh
python3 -B checks/staircase.py
python3 -B checks/kernels.py
~~~

For the kernel check the sides are sorted. We restrict to face-connected configurations spanning the stated box with at least five cells, at least two holes, and at most two incomplete layers on each axis. Reflections and permutations of equal axes preserve all quantities. The counts below exclude permutations of unequal axes.

| Box | Labelled configurations | Symmetry orbits | Orbits with $6D=10$ | Violations |
|---|---:|---:|---:|---:|
| 2 × 2 × 2 | 76 | 5 | 2 | 0 |
| 2 × 2 × 3 | 486 | 51 | 5 | 0 |
| 2 × 3 × 3 | 1890 | 162 | 5 | 0 |
| 3 × 3 × 3 | 5731 | 204 | 4 | 0 |

The scripts use integer supporting planes and exact fractions. They check the finite claims only. The reduction and general bounds require mathematical review.

## Provenance

AI-assisted work in progress. The coordinating researcher selected the topic and requested parallel exploration. OpenAI Codex and its parallel agents developed the arguments and verification code. A separate Qoder session was tasked with independent analysis. This repository does not attest to independent human verification, formal verification or journal acceptance. Corrections and counterexamples are welcome.
