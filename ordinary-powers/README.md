# Coordinate projections and ordinary powers of monomial ideals

**Research preprint 0.2.0 · 15 December 2026**  
[Four-page note](https://github.com/wanli1145/polycube-hull-excess/releases/download/corner-cuts-v0.2.0/ordinary-powers.pdf) · [LaTeX](ordinary-powers.tex) · [Earlier preprint](https://github.com/wanli1145/polycube-hull-excess/releases/tag/corner-cuts-v0.1.0)

For a proper finite-colength monomial ideal in a formal power series ring over a field, we give a proposed upper bound for the length of every ordinary power using section lengths of the original ideal. A fixed variable is retained throughout. Equality at one exponent greater than one is characterized by the column heights. The leading coefficient recovers [Ma and Smirnov, Conjecture 7.3.1](https://arxiv.org/pdf/2508.19893v2#page=94).

This supplement extends the projection result in the first preprint. Its finite-power argument and equality proofs are written mathematics. The earlier [Lean files](../formal/) address the multiplicity estimate by a different route. Qoder and OpenAI Codex assisted with research. The disclosure on page 4 describes the work on this note. Independent human verification and literature review remain open. No priority or journal submission is claimed.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later. The standard-library script enumerates down-sets in fixed boxes of dimensions 1 through 5. It tests ideal membership from boundary generators at each power, independently of the cyclic allocation. See [captured output](checks.txt) for the ranges. Finite checks only test examples.

Compile `ordinary-powers.tex` with a standard LaTeX installation for the mathematical text. Run `python3 build.py` with Tectonic (packages pre-cached), ReportLab and pypdf to include the page headers, navigation and footer. The checksums cover the distributed files. Rebuilding the PDF may change its binary metadata.
