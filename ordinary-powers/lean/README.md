# Ordinary powers in Lean 4

These files were added after the [0.2.0 preprint](https://github.com/wanli1145/polycube-hull-excess/releases/tag/corner-cuts-v0.2.0). They formalize the finite-power estimate (2) on page 2 and the finite-power equality criterion on page 3 of the [note](../pdf/ordinary-powers.pdf). The PDF records the verification status at release time.

## What the statements say

* [FinitePowers.lean](FinitePowers.lean) proves `Ordinary.ordinary_powers_explicit`. The ambient ring is a formal power series ring in $p+1$ variables over any field. The input is an arbitrary set of monomial exponents whose ideal has maximal radical. The result includes finiteness of the lengths used in converting `Module.length` to natural numbers. The bound holds for every $m>0$. Index $k$ in Lean corresponds to dimension $k+1$ on the page. A section kills $p-k$ variables, always keeping variable zero.
* [EqualityPower.lean](EqualityPower.lean) proves `Ordinary.ordinary_powers_equality`. It extracts one finite generating family for the very same ideal. For every $m$ at least two, equality is equivalent to `Exchange.ConvexProfile` of its column height. That predicate requires dependence only on total degree and nondecreasing signed first differences. The proof for each eligible generating family is `Ordinary.equality_family`. The expression `projection` is defined in [Coefficients.lean](Coefficients.lean). Its expansion into the explicit expression uses `complement_mean` as in the final lines of [FinitePowers.lean](FinitePowers.lean).
* [Exchange.lean](Exchange.lean) also proves `Exchange.eventually_zero` when $p>0$, using finite support and the two exchange tests, which follow from the convex profile. A constant extension suffices for $p=0$.

For the counting argument see [Allocation](Allocation.lean), [Mass](Mass.lean), [Combine](Combine.lean), [Hinges](Hinges.lean) and [Symmetry](Symmetry.lean). For the reverse implication on column costs see [Decompose](Decompose.lean). The two local tests are connected to ordered optimality in [PairBridge](PairBridge.lean) and [ExactCost](ExactCost.lean).

The earlier [formalization](../../formal/Main.lean) treats the multiplicity inequality by a different argument. The two new targets leave the transfer of strictness to the limit, the multiplicity equality argument and the literature comparison to separate review.

## Checking the files

Use Lean 4.36.0 with the pinned mathlib checkout from [lakefile.toml](../../formal/lakefile.toml) and its dependencies already built or cached. Use Python 3.10 or later. Starting in the repository root, one way to prepare a local environment is

```sh
cd formal
lake update
lake exe cache get
export LEAN_BIN="$(lean --print-prefix)/bin"
export MATH_PACKAGES="$PWD/.lake/packages"
cd ..
export LEAN_BUILD="$PWD/build-ordinary"
python3 -Bu ordinary-powers/lean/verify.py --packages "$MATH_PACKAGES" \
  --bin "$LEAN_BIN" --out "$LEAN_BUILD" --jobs 2
```

The build directory must be new or empty. The script checks the mathlib revision, builds the local import closure and checks the printed axiom lists. The optional `--prior-build` flag trusts existing compiled objects for older files after checking their source bytes. Omit it for a fresh local build.

For a separate replay, place compatible `leanexport` and `lean4lean` executables in `LEAN_BIN` and run

```sh
python3 -Bu ordinary-powers/lean/replay.py --out check-both \
  -m FinitePowers -m EqualityPower \
  Ordinary.ordinary_powers_explicit Ordinary.ordinary_powers_equality
```

The replay script writes a new subdirectory beside itself. See [bound](replay-bound.txt), [equality](replay-equality.txt) and [combined replay](replay-both.txt) for captured summaries. The dependency sets overlap. The checks assume a working toolchain, exporter and checker. Only `propext`, `Classical.choice` and `Quot.sound` occur as axioms in these exports. Checking formal declarations leaves the identification with the mathematical question for the reader.

The project organizer chose the research direction and coordinated parallel work. OpenAI Codex and its agents wrote and tested this formalization. Qoder participated in mathematical exploration. Human expert review is pending.
