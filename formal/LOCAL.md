# Reading the local ring proof

[LocalBound.lean](LocalBound.lean) states the result in full. The main quantity is the **ratio** of two ordinary Hilbert–Samuel multiplicities. The argument keeps that ratio until the very last step. Write $P_d(x)=\prod_{i=0}^{d-1}(x+i)$.

## Where the dimension enters

For $A=I,\mathfrak m$, write $L_A(n)=\ell_R(R/A^n)$. The proof of [hilbert_samuel](LocalBound.lean) uses three ingredients.

1. [HilbertFiltration](HilbertFiltration.lean) and [HilbertDifferences](HilbertDifferences.lean) give eventual polynomiality. On a pair of stable filtrations, multiplication by a generator compares successive quotients. Its kernel and cokernel reduce the number of generators still to be treated. Taking a discrete antiderivative recovers the polynomial.
2. [GrowthUpper](GrowthUpper.lean) replaces each of $d$ parameters by its $n$th power, at a cost of at most $n$ in colength. [GrowthPrimary](GrowthPrimary.lean) uses $\mathfrak m^b\subseteq I$ to transfer the estimate. In the other direction [GrowthLower](GrowthLower.lean) uses a prime chain of length $d$ and Artin–Rees. Each step adds one power of $n$ to the growth lower bound.
3. [HilbertLimits](HilbertLimits.lean) and [LocalLimits](LocalLimits.lean) force the degree to be exactly $d$ and give a positive limit of $d!L_A(n)/n^d$. This supplies the hypotheses of [LocalTransfer](LocalTransfer.lean).

## From a local ring to polynomials

[ResidueExtension](ResidueExtension.lean) preserves both sequences term by term under $R\to R[z]_{\mathfrak m R[z]}$. The closed fibre is a field. Each simple factor becomes a single new simple factor, so the length stays unchanged.

[Form](Form.lean) constructs $G=\operatorname{gr}_{\mathfrak m} R$ as a quotient of the Rees algebra. If $J=I^*$, then $J^n\subseteq (I^n)^*$. Consequently

$$
L_I(n)\le \dim_k G/J^n,\qquad L_I(1)=\dim_k G/J,\qquad
L_{\mathfrak m}(n)=\dim_k G/G_+^n.
$$

[GrGenerators](GrGenerators.lean) produces degree-one generators and [GrHomogeneous](GrHomogeneous.lean) extracts homogeneous relations. [Eliminate](Eliminate.lean) and [Normalize](Normalize.lean) remove variables while keeping $G$ finite and preserving $G_+^{n+c}\subseteq(y_1,\ldots,y_s)^n$ for a fixed shift $c$. Why can one always remove a variable if $s>d$? The answer comes from a lower bound on dimensions.

## Both directions of the rank comparison

Write $S=k[t_1,\ldots,t_s]$, acting on $G$ via $t_i\mapsto y_i$. For a finite $S$-module of generic rank $\rho$, [GenericRank](GenericRank.lean) embeds a free module of rank $\rho$ with cokernel killed by a nonzero $h$. For a finite-colength ideal $a$, a fixed power of each variable occurs as a leading term in $a$. Thus standard exponents for $(a^n,h)$ lie in a box of side $O(n)$ and fail to dominate the leading exponent of $h$ in at least one coordinate. [Hypersurface](Hypersurface.lean) and [FiniteExtension](FiniteExtension.lean) bound their count by $O(n^{s-1})$.

* [RankLower](RankLower.lean) uses multiplication by $h$ to get the lower comparison. Apply it to the origin ideal. By [Origin](Origin.lean), [RankControl](RankControl.lean) and [Parameters](Parameters.lean), the rank must vanish if $s>d$. This gives a polynomial relation. At $s=d$ it gives $\rho\le e(R)$.
* [Contraction](Contraction.lean), [Torsion](Torsion.lean) and [FiniteExtension](FiniteExtension.lean) give the upper comparison. At $s=d$, take $a$ to be the inverse image of $J$. Then

$$
\dim_k G/J^n\le \rho\,\dim_k S/a^n+O(n^{d-1}),\qquad S/a\hookrightarrow G/J.
$$

[Transfer](Transfer.lean) uses these facts to bound the ratio by the multiplicity of $a$. Applied to $G_+$, the upper comparison rules out rank zero because $e(R)>0$. Thus the integer rank also gives $e(R)\ge1$.

## The last comparison

[InitialDefs](InitialDefs.lean), [Initial](Initial.lean), [Standard](Standard.lean) and [Reduction](Reduction.lean) pass to $M=\operatorname{in}(a)$. Standard monomials give equality of colengths at level one. The inclusion $M^n\subseteq\operatorname{in}(a^n)$ gives an upper bound for the dimension of $S/a^n$ at every level. The [monomial bound](Monomial.lean) therefore gives

$$
P_d\!\left((e_R(I)/e(R))^{1/d}\right)
\le P_d\!\left(e_S(M)^{1/d}\right)
\le d!\,\dim_k S/M
\le d!\,\ell_R(R/I).
$$

Finally apply $ax+i\le a(x+i)$ with $a=e(R)^{1/d}\ge1$ to obtain the second product inequality of [LocalBound](LocalBound.lean).

## A separate route for power series

[Scaling](Scaling.lean) divides each standard exponent for a power by $q$, keeping the remainder in each coordinate. There are at most $q^d$ choices of remainders. This gives $L(nq)\le q^dL(n)$ for polynomial ideals of finite colength. [SeriesLift](SeriesLift.lean) and [PowerBound](PowerBound.lean) transfer the estimate by truncation to arbitrary primary ideals supported at the closed point of a power series ring. [Multiplicity](Multiplicity.lean) proves that the normalized limit then equals the infimum over positive indices. The general local ring argument uses polynomiality for $R$ itself.

See the [reproduction instructions](README.md#reproduce-the-lean-check) and the [source question](https://arxiv.org/pdf/1711.06951v2#page=1). Independent review of the correspondence between the two statements is welcome.
