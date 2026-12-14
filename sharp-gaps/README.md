# Sharp gaps for monomial ideals and bounds for products in regular local rings

**Research supplement 0.3.0 · 15 December 2026**  
[Eight-page PDF](pdf/results.pdf) · [LaTeX](results.tex) · [Input estimate](../ordinary-powers/pdf/ordinary-powers.pdf) · [Lean for the input](../ordinary-powers/lean/)

The supplement builds on the coordinate sections of the original ideal, with one parameter always retained.

| Result | Scope |
|---|---|
| Theorem A, pages 1–3 | Sharp least positive deficits at each power and at the multiplicity limit for primary monomial ideals in a formal power series ring over a field. The same ideal attains both minima in each dimension. |
| Theorem B, pages 4–5 | A product bound for different monomial ideals in every dimension. For arbitrary primary ideals in regular local rings it holds for every number of factors in dimensions 1–4, and for up to 7, 3 and 2 factors in dimensions 5, 6 and 7 respectively. |
| Theorem C, pages 6–7 | A scalar comparison along multiples in every positive-dimensional regular local ring, with an equality criterion at the starting power. |

In dimension four the least positive gap for the square in Theorem A is 7/3. For multiplicity it is 8/3. Theorem B uses an ordered parameter filtration. Page 5 exhibits a failure of that comparison step in dimension five with eight factors. This leaves the product inequality open there by this method.

The three results here are paper proofs. The separate Lean sources cover the earlier monomial bound and its finite-power equality test. This AI-assisted work awaits independent human review and further comparison with prior work. The PDF gives the references and disclosure. No journal submission or priority claim is made.

## Exact tests

Run these in this directory with Python 3.10 or newer and assertions enabled. They use only the standard library. The adjacent text files record the corresponding output.

```sh
python3 -B boxes.py
python3 -B gaps.py
python3 -B products.py
python3 -B scalar.py
shasum -a 256 -c SHA256SUMS
```

* `boxes.py` adapts the previous finite-box test to verify the sharp lower bounds, whenever positive, by direct membership in ordinary powers. It also checks coefficients in Theorem B.
* `gaps.py` checks the two-dimensional formula, assignment weights and optimal costs for the proposed extremizers by finite convolution.
* `products.py` uses exact binary elimination for examples in four variables and the five-variable comparison obstruction.
* `scalar.py` checks the coefficient identity, powers, equality along multiples, two nonmonomial examples and the singular boundary.

Finite tests only cover the specified samples. To rebuild the typeset article, compile `results.tex` with LaTeX. Running `python3 build.py` with Tectonic and cached TeX packages, pypdf and ReportLab also adds navigation and page furniture. A rebuild can change the PDF metadata.
