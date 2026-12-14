# Corner cuts, lattice column counts, and stability in the positive orthant

**Working paper · 14 December 2026 · AI-assisted · independent review invited.**

How many lattice points must lie outside an upward-closed convex set in the positive orthant if the omitted volume is fixed? We propose a sharp bound, with equality for integral simplex cuts, and a quantitative estimate near equality. The proof combines a coordinate section inequality with a quadrature formula that is exact on the height functions of integral simplex cuts. It gives a bound for polycubes with full layers in each direction. It also yields proposed proofs of [Ma–Smirnov, Conjecture 7.3.1](https://arxiv.org/pdf/2508.19893v2#page=94) and a normalized form of [Huneke–Smirnov–Validashti, Question 1.1](https://arxiv.org/pdf/1711.06951v2#page=1). Sections 1–5 are self-contained. Section 6 states the algebraic inputs for the latter application.

## 1. Main statements and scope

Use $\mathbb N=\{0,1,\ldots\}$, write $O_d=\mathbb R_{\ge0}^d$, and let $d\ge2$. An upper set is a set $K$ satisfying $K+O_d\subseteq K$. In this note a corner cut $C$ means $O_d\setminus K$ where $K\subseteq O_d$ is a closed convex upper set and $C$ is bounded. Boundary conventions matter for lattice points. Points on $K$ are excluded from $C$.

For the application to local rings, one coordinate is the height and the remaining $p=d-1$ coordinates form the domain of integration. In dimension three, for instance, the integral in (7) is over a two-dimensional quadrant. The sharp length estimate is stated in (15).

Write $v=|C|$, $T=(d!v)^{1/d}$, and $a_i=|C\cap\{x_i=0\}|_{d-1}$. Write $C_J$ for the section in which all coordinates in $J$ vanish, using the remaining axes as its ambient orthant. Let $\Delta_T=\{x\in O_d:\sum_i x_i<T\}$.

**Proposition A (coordinate sections).** The following bounds hold.

$$
\prod_{i=1}^d ((d-1)!\,a_i)\ \ge\ T^{d(d-1)},\qquad
\sum_{i=1}^d (d-1)!\,a_i\ \ge\ dT^{d-1}.
$$

For $v>0$ put $\eta=\sum_i (d-1)!\,a_i/(dT^{d-1})-1$. There is a dimension-dependent constant $c_d$ such that
$$
|C\mathbin\triangle\Delta_T|\le c_d\,v\sqrt\eta.
$$
The exponent $1/2$ cannot be increased. The product inequality allows an independent scaling of each axis, and hence its equality shapes are coordinate simplices up to that scaling.

**Proposition B (lattice count).** With the same conventions,
$$
\#(C\cap\mathbb N^d)\ \ge\ \binom{T+d-1}{d}
=\frac{T(T+1)\cdots(T+d-1)}{d!}.
$$
The bound is attained for the standard cuts $\Delta_q$ with integer $q\ge0$.

**Polycube application.** Let $P$ be a nonempty union of unit coordinate cubes with lattice anchors, let $B$ be its minimal axis-aligned box, and put $D=|\operatorname{conv}P|-|P|$, $H=|B|-|P|$, $V=H-D$. Assume that in each coordinate direction at least one whole layer perpendicular to that direction is present. Then
$$
H\ \ge\ \binom{(d!V)^{1/d}+d-1}{d}.
\tag{1}
$$
Subtracting $V$ from the right side leaves a strictly increasing function of $V$. Thus this is a sharp upper bound on $H$ at prescribed $D$, with exact equality on an infinite sequence of $D$. In particular,
$$
H\le D+\frac{(2(d-2)!\,D)^{d/(d-1)}}{d!}.
\tag{2}
$$
The leading coefficient is optimal. In dimension three (1) says $D\ge T^2/2+T/3$ with $T=(6V)^{1/3}$. The full-layer assumption matters. Thin paths running along a space diagonal can have $H$ of order $D^3$ in dimension three.

## 2. The normalized coordinate section inequality

The empty cut is immediate. For a nonempty cut the distance from the origin to $K$ is positive, so all the sections used below have positive volume. We first prove the sum inequality for every such cut. In dimension two the cut is contained in the right triangle determined by its two axis intercepts, so the area bound and AM–GM give the result.

Let $p=d-1\ge2$. Slice at $x_d=t$, with slice $C(t)$, and set
$$
b(t)=(p!\,|C(t)|)^{1/p},\qquad B_0=b(0)>0.
$$
The function $b$ is decreasing in the weak sense, convex, and zero for all sufficiently large $t$. To verify convexity, take a unit direction $\theta$ in $O_p$ and define $\rho(t,\theta)$ as the first $r\ge0$ with $(r\theta,t)\in K$. Its epigraph in $(t,r)$ is convex, by convexity and upper closure of $K$. Polar integration expresses $b$ as a constant times the $L^p$ norm of $\rho(t,\cdot)$ with surface measure on the positive part of the unit sphere. Pointwise convexity, monotonicity of the norm on nonnegative functions, and the triangle inequality give the claim. Closedness of the epigraph gives right continuity of $\rho$ at zero by monotonicity. Bounded convergence gives the same for $b$. Convexity and eventual vanishing imply strict decrease wherever $b>0$.

For $0<u<B_0$ the inverse $G(u)=b^{-1}(u)$ is the length of $\{t:b(t)>u\}$. It extends to a finite decreasing convex function on $[0,B_0]$ with $G(B_0)=0$. Extend it by zero to the right. There is a possibly infinite nonnegative measure $\mu$ on $(0,B_0]$ with
$$
G(u)=\int_{(0,B_0]}(a-u)_+\,d\mu(a).
\tag{3}
$$
Indeed, take the Stieltjes measure of the increasing right derivative of $G$ on $(0,\infty)$, including its jump at $B_0$. Integrating the negative right derivative from $u$ to $B_0$ gives (3) by Tonelli. For $u=0$ use monotone convergence. For $q>0$, the layer-cake identity gives
$$
\int_0^\infty b(t)^q\,dt
=\int_0^{B_0} q u^{q-1}G(u)\,du
=\frac{1}{q+1}\int a^{q+1}\,d\mu(a).
\tag{4}
$$
In particular $\int a^{p+1}\,d\mu=T^d$ since $\int b^p=p!v=T^d/d$. As $a\le B_0$, (4) gives $\int b^{p-1}\ge T^d/(pB_0)$.

Let $F_i=p!a_i$. Integrating the sum inequality in dimension $p$ over $t$ yields
$$
\sum_i F_i
\ \ge\ B_0^p+p^2\int_0^\infty b(t)^{p-1}\,dt
\ \ge\ B_0^p+\frac{pT^d}{B_0}
\ \ge\ dT^{d-1}.
\tag{5}
$$
The last step is AM–GM. To obtain the product inequality, apply the sum inequality after the determinant-one change $x_i\mapsto\lambda_i x_i$ with $\lambda_i=F_i/(\prod F_i)^{1/d}$. This replaces $F_i$ by $F_i/\lambda_i$.

A consequence for every $1\le k\le d$ is
$$
\operatorname{avg}_{|J|=d-k}\ k!\,|C_J|_k\ \ge\ T^k.
\tag{6}
$$
Apply the product inequality to every $r$-dimensional coordinate section. The geometric mean of the normalized $(r-1)$-section volumes of this section is at least its normalized $r$-volume to the power $(r-1)/r$. When all $r$-sections are used each $(r-1)$-section occurs equally often. Descend from $r=d$ to $r=k+1$, then take AM–GM. For $k=d$ this is the identity defining $T$.

## 3. Stability

Dilate so that $T=1$. For $\eta\ge1$ the claim follows from $|C\triangle\Delta_1|\le 2v$. For $0\le\eta\le1$, the product bound gives
$$
0\le\sum_i (F_i-1-\log F_i)\le d\eta.
$$
Consequently $F_i$ lie in a compact subinterval of $(0,\infty)$ depending only on $d$, $\sum_i(F_i-1)^2=O_d(\eta)$ and $\sum_i F_i^{-1}=d+O_d(\eta)$ by expansion about 1. In dimension two, the intercept triangle contains the cut and its area exceeds $v$ by $O(\eta)$ since $F_1F_2\le(1+\eta)^2$. Its intercepts are $1+O(\sqrt\eta)$, proving the claim in this dimension.

Suppose $p=d-1\ge2$. Apply the slicing argument to each coordinate $i$ in turn. In the notation of (3) and (4), $B_0^p=F_i$ and $d\nu=a^{p+1}d\mu$ defines a probability measure. The total slack in (5) is $d\eta$, so
$$
p\left(\mathbb E_\nu[1/a]-1/B_0\right)\le d\eta.
$$
In particular $\mathbb E_\nu[B_0/a-1]=O_d(\eta)$. Compare $b(t)$ with $b_*(t)=B_0(1-B_0^p t)_+$. Its inverse is $g_{B_0}(u)$ where $g_a(u)=(a-u)_+/a^{p+1}$. Formula (3) gives $G=\mathbb E_\nu[g_a]$. For $0<a\le B_0$,
$$
g_{B_0}(u)\ge (a/B_0)^p g_a(u),\qquad
\int_0^\infty p u^{p-1}g_a(u)\,du=1/d.
$$
The weighted $L^1$ distance of the two kernels is at most $2(1-(a/B_0)^p)/d$. Use $1-(a/B_0)^p\le p(B_0/a-1)$. For each $u$ the superlevel sets in $t$ are initial intervals. Applying layer cake to their symmetric difference gives
$$
\int_0^\infty |b(t)^p-b_*(t)^p|\,dt
=\int_0^\infty p u^{p-1}|G(u)-g_{B_0}(u)|\,du
=O_d(\eta).
$$
For $X$ uniform on $C$, the $i$th marginal density is $d\,b(t)^p$. The probability density $d\,b_*(t)^p$ has first moment $1/((d+1)F_i)$. Truncating before comparing marginals avoids any requirement of a diameter bound. Thus for $W(x)=\sum_i\min(x_i,2)$,
$$
\mathbb E W(X)\ \le\ \frac{1}{d+1}\sum_i F_i^{-1}+O_d(\eta)
=\frac{d}{d+1}+O_d(\eta).
$$
The mean on $\Delta_1$ is exactly $d/(d+1)$. The sets have equal volume and $\Delta_1=\{W<1\}$, so
$$
\int_{C\setminus\Delta_1}(W-1)+\int_{\Delta_1\setminus C}(1-W)=O_d(v\eta).
$$
Put $m=|\Delta_1\setminus C|$. The part of $\Delta_1$ with $1-W\le h$ has volume $v(1-(1-h)^d)\le dvh$ for $0\le h\le1$. Taking $h=m/(2dv)$ bounds the second integral below by $m^2/(4dv)$. This proves the square-root estimate. For optimality dilate two axes of $\Delta_1$ by $e^s,e^{-s}$, keeping the others fixed. Then $\eta=(2\cosh s-2)/d$ and the symmetric difference has volume of order $|s|v$. For the latter assertion, slice by rays $x=r\theta$ with $\sum\theta_i=1$. The changed radial threshold is $(1-s(\theta_1-\theta_2)+O(s^2))^{-1}$, uniformly in $\theta$, and $|\theta_1-\theta_2|$ has positive mean. For equality, two such cuts agreeing almost everywhere have identical closed upper complements since those are full-dimensional closed convex sets.

## 4. A lattice quadrature and its inverse

For a finite-support function $g$ on $\mathbb N^p$, let $S_p(g)=\sum_{m\in\mathbb N^p}g(m)$. Write $I_p(f)=\int_{O_p} f$ and use evaluation at the origin for both operations in dimension zero. Subscripts $J$ on functions mean restriction to $x_i=0$ for $i\in J$. Write $\left\{{n\atop k}\right\}$ for Stirling numbers of the second kind and $\left[{n\atop k}\right]$ for unsigned Stirling numbers of the first kind.

**Quadrature lemma.** Let $f:O_p\to\mathbb R_{\ge0}$ be convex with bounded support. Suppose $g(m)\ge f(m)$ and $g$ has finite support. Then
$$
I_p(f)\le Q_p(g):=
\sum_{j=0}^p (-1)^j\frac{(p+1-j)!}{(p+1)!}
\left\{{p+1\atop p+1-j}\right\}
\operatorname{avg}_{|J|=j} S_{p-j}(g_J).
\tag{7}
$$
The alternating expression on the right is a nonnegative linear combination of the individual $g(m)$.

For $p=0$ this follows from the majorant assumption. In the unit cube in dimension $p\ge1$ take the bands
$$
q\le t_1+\cdots+t_p\le q+1,\qquad q=0,\ldots,p-1.
$$
Every vertex of a band is Boolean. Two fractional coordinates allow perturbations in opposite directions preserving the sum, and with exactly one fractional coordinate the bounds on the sum are both strict, permitting a perturbation in that coordinate. Thus every $t$ in the band is a convex combination of its Boolean vertices. One can choose the coefficients measurably by listing the finitely many simplices spanned by affinely independent subsets of these vertices and using the first containing $t$. They cover the band because any affine dependence in a convex representation allows elimination of at least one vertex. Boundary ties between bands have measure zero.

Apply convexity at $m+t$ and integrate over the bands. Average the rule over coordinate permutations. The resulting weights $w_\epsilon\ge0$ for $\epsilon\in\{0,1\}^p$ are symmetric, sum to 1, and are independent of the translate $m$. We obtain
$$
\int_{m+[0,1]^p}f\le\sum_\epsilon w_\epsilon f(m+\epsilon)
\le\sum_\epsilon w_\epsilon g(m+\epsilon).
$$
The first inequality is an equality whenever $f$ is affine on each translated band. Sum over $m\in\mathbb N^p$. The coefficient of $g(n)$ depends only on its zero set $Z=\{i:n_i=0\}$ and equals
$$
w(Z)=\sum_{\epsilon:\ \epsilon_i=0\ (i\in Z)} w_\epsilon.
$$
In particular all point weights are nonnegative. By symmetry and binomial inversion there are constants $\gamma_j$ with $w(Z)=\sum_{J\subseteq Z}\gamma_{|J|}$. Hence the rule is of the form $\sum_j c_j\operatorname{avg}_{|J|=j}S_{p-j}(g_J)$ with $c_j=\binom pj\gamma_j$.

To determine these coefficients take $f_N(x)=(N-\sum_i x_i)_+$ for each positive integer $N$ and $g_N$ its lattice restriction. This function is affine on each translated band. Integration and counting weak compositions give
$$
I_p(f_N)=\frac{N^{p+1}}{(p+1)!},\qquad
S_{p-j}((g_N)_J)=\binom{N+p-j}{p+1-j}.
$$
These polynomials in $N$ on the right have distinct degrees, determining the rule uniquely. Write $z^{\overline k}=z(z+1)\cdots(z+k-1)$. The polynomial identities
$$
z^n=\sum_{k=1}^n (-1)^{n-k}\left\{{n\atop k}\right\}z^{\overline k},
\qquad
z^{\overline n}=\sum_{k=1}^n\left[{n\atop k}\right]z^k
$$
follow by multiplication using $z\,z^{\overline k}=z^{\overline{k+1}}-kz^{\overline k}$ and $z^{\overline{n+1}}=(z+n)z^{\overline n}$. In particular the first gives exactly the coefficients in (7). The majorant step precedes binomial inversion, which is essential for the sign of the inequality.

**An explicit rule.** There is also a direct construction of the averaged weights. For fixed $t\in[0,1]^p$ and $U$ uniform on $[0,1)$ let $s_j=\sum_{i\le j}t_i$ and $s_0=0$. The Boolean vector
$$
Y_j=\lfloor U+s_j\rfloor-\lfloor U+s_{j-1}\rfloor
$$
has conditional mean $t$ and coordinate sum in the two adjacent integers bounding $s_p$. Thus the same band argument applies. For uniformly distributed $t$ the successive fractional parts of $U+s_j$, including $j=0$, are independent uniforms. Each carry is a descent in their relative order. After averaging over coordinate permutations, a vertex with $r$ ones has weight $A(p+1,r)/((p+1)!\binom{p}{r})$, with $A(n,r)$ the number of permutations of $n$ objects having $r$ descents. This gives a separate finite check of the coefficients in (7).

**Inversion.** Averaging a further coordinate restriction of an averaged restriction gives the uniform average of restrictions of the combined size. Every final subset has the same number of intermediate subsets. Consequently the two triangular changes of basis above, with the factorial normalizations from (7), give
$$
\begin{aligned}
 S_p(g)&=\sum_{j=0}^p\frac{(p+1-j)!}{(p+1)!}
 \left[{p+1\atop p+1-j}\right]
 \operatorname{avg}_{|J|=j} Q_{p-j}(g_J)\\
 &\ge\sum_{j=0}^p\frac{(p+1-j)!}{(p+1)!}
 \left[{p+1\atop p+1-j}\right]
 \operatorname{avg}_{|J|=j} I_{p-j}(f_J).
\end{aligned}
\tag{8}
$$
Equivalently, substitute (7) into the first line. The composition is again a linear combination of averaged lattice sums. Testing on all $g_N$ proves the identity, by the same distinct-degree argument. The second line follows from (7) on each restriction and positivity of the inverse coefficients.

**Application to a corner cut.** Choose a height coordinate $i$, write $y$ for the remaining $p=d-1$ coordinates, and let $f(y)$ be the first height at which the column enters $K$. It is convex by its epigraph and has bounded support. Let $g(m)=\lceil f(m)\rceil$, the number of nonnegative integer heights strictly below $f(m)$. Then $S_p(g)=\#(C\cap\mathbb N^d)$, and $I_{p-j}(f_J)=|C_J|_{d-j}$ for $i\notin J$. Average (8) over the choice of $i$. Each subset of size $j$ is equally represented. With (6) we get
$$
\#(C\cap\mathbb N^d)
\ge \frac{1}{d!}\sum_{k=1}^d\left[{d\atop k}\right]
\operatorname{avg}_{|J|=d-k} k!\,|C_J|_k
\ge \frac{T^{\overline d}}{d!}.
\tag{9}
$$
Retaining the excess for $k=d-1$ gives, for a nonempty cut,
$$
\#(C\cap\mathbb N^d)\ge\binom{T+d-1}{d}+
\frac{\eta\,T^{d-1}}{2(d-2)!}.
\tag{10}
$$
Here $\left[{d\atop d-1}\right]=\binom d2$. Equality in Proposition B forces $\eta=0$, hence $C=\Delta_T$ by Section 3. Its lattice count is $\binom{\lceil T\rceil+d-1}{d}$, giving equality precisely for integer $T$.

## 5. From full layers to one dominant corner

Write $B=\prod_i[0,b_i]$ after a lattice translation and $K=\operatorname{conv}P$. A full layer perpendicular to axis $i$ is a slab $\ell_i\le x_i\le\ell_i+1$ throughout $B$, formed by occupied cubes with $i$th anchor coordinate $\ell_i$. Fix one such layer for each $i$. After removing these slabs the remaining region splits into at most $2^d$ corner boxes. Use closures, discard those of zero volume, and measure coordinates inward from the corresponding corner of $B$ by reflections and translations.

In these local coordinates let $A=\prod_i[0,L_i]$ be a corner box, with $L_i=\ell_i$ or $b_i-\ell_i-1$. Each inner facet $x_i=L_i$ of $A$ is contained in $K$. Joining any point of $K\cap A$ to the point with just its $i$th coordinate increased to $L_i$ shows that $K\cap A$ is upper within $A$. Thus $(K\cap A)+O_d$ is a closed convex upper set, has the same intersection with $A$ as $K$, and contains everything in $O_d$ outside $A$. Its complement is a bounded cut $C_\alpha$ indexed by the chosen corner $\alpha$.

For each $m\in C_\alpha\cap\mathbb N^d$, the cube $m+[0,1]^d$ in these coordinates lies in $A$ because $m_i<L_i$. It is missing from $P$, since otherwise its corner $m$ belongs to $K$. These missing cubes are all distinct, including across different corner boxes. With $v_\alpha=|C_\alpha|$, $T_\alpha=(d!v_\alpha)^{1/d}$, and $T=(d!V)^{1/d}$, we have
$$
\sum_\alpha v_\alpha=V,\qquad
H\ge\sum_\alpha\#(C_\alpha\cap\mathbb N^d)
\ge\sum_\alpha\binom{T_\alpha+d-1}{d}
\ge\binom{T+d-1}{d}.
\tag{11}
$$
The last inequality follows termwise from $\sum_\alpha v_\alpha^{k/d}\ge V^{k/d}$ for $1\le k\le d$. Subtracting $V$ and retaining the degree $d-1$ term in $T$ gives (2). Face connectivity is unnecessary for (11).

For equality examples fix integer $q\ge1$ and take $b_i\ge q+1$ for all $i$. Delete precisely the cubes with anchors $m$ satisfying $\sum_i m_i<q$. The remaining cubes are face-connected by coordinate increases to the far corner, and the far layers are full. The hull is $B\cap\{\sum_i x_i\ge q\}$. Indeed every remaining cube satisfies the inequality, and all vertices of the clipped box, including $q e_i$, belong to remaining cubes. Thus $V=q^d/d!$ and $H=\binom{q+d-1}{d}$. This gives the asserted leading coefficient in (2) as $q\to\infty$.

For $V>0$ define the normalized excess, weights and exponent by
$$
\varepsilon=\frac{H-\binom{T+d-1}{d}}{T^{d-1}/(2(d-2)!)},\qquad
u_\alpha=v_\alpha/V,\qquad r=(d-1)/d.
$$
Omit zero-volume cuts. By (10) and the termwise comparison in (11),
$$
\varepsilon\ge\sum_\alpha u_\alpha^r-1+
\sum_\alpha \eta_\alpha u_\alpha^r.
\tag{12}
$$
If $u_*$ is a maximal weight then $\sum_\alpha u_\alpha^r\ge u_*^{-1/d}$, so $u_*\ge(1+\varepsilon)^{-d}$. For $\varepsilon\le1$ this implies $1-u_*=O_d(\varepsilon)$ and $\eta_*=O_d(\varepsilon)$. Section 3 gives
$$
\big|(B\setminus K)\mathbin\triangle\Delta_T^{(*)}\big|
\le O_d(\sqrt\varepsilon)\,V.
\tag{13}
$$
Here $\Delta_T^{(*)}$ is the full simplex in the inward orthant at this corner, even if part of it extends beyond $B$. In fact the other cuts have total volume $(1-u_*)V$, and enlarging the comparison simplex from $T_*$ to $T$ adds exactly that volume again. For $\varepsilon>1$ the bound is immediate by equal total volumes. If equality holds in (11) with $V>0$, (12) forces a single cut with $\eta=0$. Equality in the lattice bound forces integral $T$, and equality in the first step of (11) determines the entire missing cube set. The case $V=0$ gives equality in (11) exactly for the full box.

## 6. Applications to multiplicity and colength

This section uses standard facts about multiplicities for the reduction from general local rings. We include the monomial case in full. The argument is a proposed solution to the specific questions as worded in the cited versions. The current priority status and the algebraic reduction deserve independent verification.

**Monomial projections.** Let $R=k[[x_0,\ldots,x_p]]$ with $d=p+1$, and let $I$ be a monomial ideal primary to the maximal ideal. Its Newton polyhedron is $K=\operatorname{conv}\{a_1,\ldots,a_s\}+O_d$, where $a_h$ are exponent vectors of a monomial generating set. The cut $C$ is bounded because $I$ contains a power of every variable. For $m\in\mathbb N^p$, use
$$
g(m)=\min\{t\in\mathbb N:x_0^t x_1^{m_1}\cdots x_p^{m_p}\in I\}.
$$
This majorizes the real height of $K$ along $x_0$. For $J\subseteq\{1,\ldots,p\}$ the monomial basis gives $S_{p-|J|}(g_J)=\ell(R/(I+(x_i:i\in J)))$.

For completeness let $E(I^n)$ denote the exponent set of $I^n$. Then
$$
(n+s)K\cap\mathbb N^d\ \subseteq\ E(I^n)\ \subseteq\ nK\cap\mathbb N^d.
$$
For the first inclusion write the given vector as a nonnegative combination of $a_h$ with coefficients summing to $n+s$, plus a vector in $O_d$. Rounding all coefficients down leaves at least $n$ copies of the generators, whose exponent sum is dominated coordinatewise by the given vector. The second inclusion follows from the definition of $K$. Thus $\ell(R/I^n)$ is bounded between the lattice counts of $nC$ and $(n+s)C$. The bounded cut has polyhedral boundary of measure zero, so Riemann sums give $e(I)=d!\lim_n\ell(R/I^n)/n^d=d!|C|$. The same argument works for monomial ideals in the polynomial ring supported at the origin.

Multiplying (7) by $d!$ proves
$$
e(I)\le\sum_{j=0}^{d-1}(-1)^j(d-j)!
\left\{{d\atop d-j}\right\}
\operatorname{avg}_{J\subseteq\{1,\ldots,d-1\},\ |J|=j}
\ell\big(R/(I+(x_i:i\in J))\big).
\tag{14}
$$
This is precisely [Ma–Smirnov, Conjecture 7.3.1, p. 94](https://arxiv.org/pdf/2508.19893v2#page=94), where their $d$ is our $p$. Keeping $x_0$ out of the subsets is important. For $d=4$ the coefficients of the unaveraged sums are $24,-12,14/3,-1$, agreeing with their Remark 7.3.2. Their [Theorem 7.3.5, pp. 95–96](https://arxiv.org/pdf/2508.19893v2#page=95) gives a reduction for a mixed multiplicity conjecture. Our derivation of (14) is independent of that theorem.

**Equality in (7) and (14).** For $p\ge1$, equality in (7) holds precisely when $g=f$ at all lattice points and
$$
f(y)=h(y_1+\cdots+y_p)
$$
for a convex nonnegative function $h$ of bounded support that is affine on each unit interval with integer endpoints. Here and below “each unit interval” refers to $[n,n+1]$ for $n\in\mathbb N$.

First, the convex combinations in the proof of (7) can give strictly positive mass to every vertex of a band at each interior point. Subtract a small positive fraction of the barycenter of all vertices and renormalize the remainder to lie in the band. For a measurable choice use the first sufficiently small dyadic fraction and the earlier simplex rule on the remainder. The symmetrization still yields exactly (7), by the polynomial argument. All lattice point weights are now positive, since the zero vertex has positive weight in the bottom band of each translated cube. Consequently equality implies $g(n)=f(n)$ at every lattice point $n$. For equality, the Jensen gap must also vanish almost everywhere in each band. At an interior point with zero gap a supporting affine function for $f$ touches every vertex, because all their coefficients are positive. Convexity forces equality with this affine function throughout the closed band, including on its boundary.

If $p=1$ this suffices. For $p\ge2$, fix $i\ne j$ and in band interiors put $\psi=\partial_i f-\partial_j f$. Start inside a band at a generic point and travel in the positive $i$th direction. One can choose the point to avoid simultaneous crossings of two dividing hyperplanes, since the forbidden choices lie in a countable union of proper affine hyperplanes. Across a facet where $y_i$ is integral the gradient changes by a nonnegative multiple of $e_i$, by continuity and convexity. Across a facet where $\sum y_i$ is integral it changes by a multiple of the all-ones vector. These are the only crossings. Hence $\psi$ is nondecreasing and eventually zero by bounded support, so $\psi\le0$ on the starting band. Reversing the roles of $i,j$ proves the opposite inequality. The gradient therefore has equal components in every band interior. Each closed band has affine restriction constant on fixed-sum sections. Every segment joining two points of the same sum meets only finitely many closed bands and the restrictions agree on their intersections. This proves $f(y)=h(\sum y_i)$, and restricting to an axis gives the asserted properties of $h$. The converse follows immediately by bandwise affinity.

For (14) this says that the monomials of $I$ are exactly the exponents with
$$
a_0\ge h(a_1+\cdots+a_p)
$$
for such an $h$ with integral values on $\mathbb N$ and $h(0)>0$. In the converse direction the whole epigraph is recovered from its integral points. Each point on the graph is a convex combination of graph points over the integral vertices of the band containing its base point, and vertical increases are allowed in the Newton polyhedron. This proves the sufficiency for monomial ideals as well. For $p=0$ the monomial ideal inequality (14) is always an equality, whereas equality in (7) still requires agreement at the sole lattice point.

**A normalized length inequality.** Proposition B gives
$$
\ell(R/I)\ge\#(C\cap\mathbb N^d)\ge
\binom{e(I)^{1/d}+d-1}{d}
$$
for every such monomial ideal. Membership in $I$ implies membership of the exponent in $K$, so integral closure is unnecessary. The following argument proposes the stronger normalized inequality for every Noetherian local ring $(R,\mathfrak m)$ of dimension $d\ge1$ and every $\mathfrak m$-primary ideal $I$.
$$
\boxed{\displaystyle
\binom{(e_R(I)/e(R))^{1/d}+d-1}{d}\ \le\ \ell_R(R/I).}
\tag{15}
$$
Here $e(R)=e_R(\mathfrak m)$. For $d=1$ the monomial estimate is immediate, and the same reduction applies. The proof follows the scalar multiplicity arguments of [Huneke–Smirnov–Validashti, proof of Theorem 3.1, pp. 4–5](https://arxiv.org/pdf/1711.06951v2#page=4). The nonlinear inequality (15) requires tracking the ratio explicitly.

1. Extend the residue field to an infinite field if needed by $R\to R[z]_{\mathfrak m R[z]}$. This flat local map has a field as its closed fiber. It preserves lengths of the extended finite-length modules and hence Hilbert–Samuel functions and multiplicities.
2. Let $G=\operatorname{gr}_{\mathfrak m}R$ and $J=I^*$ be the homogeneous form ideal. Use the homogeneous maximal ideal for lengths and multiplicities in $G$. Then $\ell(G/J)=\ell(R/I)$, $e(G)=e(R)$ and $e_R(I)\le e_G(J)$. Indeed $J^n\subseteq(I^n)^*$, and passing to associated graded quotients preserves lengths. The identity of ring multiplicities follows from equality of the two maximal-ideal Hilbert functions.
3. Take a linear Noether normalization $S=k[t_1,\ldots,t_d]\subseteq G$ over the residue field $k$ and $a=J\cap S$. The finite graded $S$-module $G$ has rank $e(G)$. To see this, choose homogeneous elements giving a basis over the fraction field, take the free submodule that they generate, and note that the torsion quotient has dimension at most $d-1$. The graded Hilbert function gives the asserted rank. For the multiplicity comparison, write $F$ for this free submodule and $U=G/F$. Reducing modulo $a^n$ gives a right exact sequence $F/a^nF\to G/a^nG\to U/a^nU\to0$. Choose $b$ with $S_+^b\subseteq a$. Since $U/a^nU$ is a quotient of $U/S_+^{bn}U$, its length is $O(n^{d-1})$ by the graded Hilbert function. Hence $\ell_S(G/a^nG)\le e(G)\ell_S(S/a^n)+O(n^{d-1})$. Here $a$ is primary to $S_+$ and $G/S_+G$ is finite-dimensional graded with degree-zero part $k$, so lengths are measured by the same vector-space dimension. Explicitly, $\ell_G(G/a^nG)=\dim_k(G/a^nG)=\ell_S(G/a^nG)$ for all $n\ge1$. The rank argument does not require $G$ to be torsion-free or equidimensional. Taking leading coefficients gives $e_G(aG)\le e(G)e_S(a)$. Now $aG\subseteq J$ gives $\ell_G(G/J^n)\le\ell_G(G/a^nG)$ for every $n$, and $S/a\hookrightarrow G/J$. Combining these comparisons gives
$$
\frac{e_R(I)}{e(R)}\le e_S(a),\qquad \ell_S(S/a)\le \ell_R(R/I).
$$
4. For any monomial order put $M=\operatorname{in}(a)$. Standard monomials give $\ell_S(S/M)=\ell_S(S/a)$, and $M^n\subseteq\operatorname{in}(a^n)$ gives $e_S(a)\le e_S(M)$ by comparing lengths for every $n$. Apply the monomial estimate to $M$ and use monotonicity to obtain (15).

For $P_d(z)=z^{\overline d}$, all coefficients are nonnegative and the degree is $d$. Consequently $P_d(c^{1/d}z)\le cP_d(z)$ whenever $c\ge1$ and $z\ge0$. Taking $c=e(R)$ in (15) implies $P_d(e_R(I)^{1/d})\le d!\ell_R(R/I)e(R)$, the bound posed in [Huneke–Smirnov–Validashti, Question 1.1, p. 1](https://arxiv.org/pdf/1711.06951v2#page=1). Their [Conjecture 2.4, p. 3](https://arxiv.org/pdf/1711.06951v2#page=3) is a separate mixed multiplicity formulation. The argument for (15) uses ordinary multiplicities throughout.

**Equality in (15) for regular rings.** If $R$ is regular, its associated graded ring is a polynomial ring. Take $S=G$. Equality forces equality in the monomial estimate for $M$. In particular $M$ contains every lattice monomial in its Newton polyhedron, since the first lattice count bound is exact. Proposition B and its equality characterization imply that the complement is an integral simplex cut. Hence $M=S_+^q$ for an integer $q\ge1$. As $a$ is homogeneous and taking its initial ideal preserves the Hilbert function, $a=S_+^q$. It follows that $I\subseteq\mathfrak m^q$, and equality of colengths gives $I=\mathfrak m^q$. If the residue field was extended, this conclusion descends by faithful flatness. Conversely the Hilbert function of a polynomial ring gives equality for each such power. In dimension one the assertion follows directly for a discrete valuation ring.

### References and status

- Askold Khovanskii and Vladlen Timorin, [On the theory of coconvex bodies](https://arxiv.org/abs/1308.1781), for the background on complements of convex sets in cones. The present cut convention counts the apex whenever it lies outside the upper set.
- Sascha Kurz, [Polyominoes with maximum convex hull: a diploma thesis and beyond](https://arxiv.org/abs/2612.18485), for context on convex hulls of polycubes. The full-layer assumption in Section 5 is part of the statement here.
- Linquan Ma and Ilya Smirnov, [Lech–Mumford constant and stability of local rings](https://arxiv.org/abs/2508.19893v2), Section 7.3, for the alternating projection inequality and a reduction to it.
- Craig Huneke, Ilya Smirnov and Javid Validashti, [A generalization of an inequality of Lech relating multiplicity and colength](https://arxiv.org/abs/1711.06951v2), Questions and Conjectures 1.1 and 2.4, Theorem 3.1 and its proof, for the comparison with local multiplicities.

The conjecture numbers refer to the linked versions. Checking those formulations does not establish priority. A fuller literature comparison and independent review of (7), (14), (15) and the stability estimate are pending. No extension of (1) to arbitrary polycubes is asserted.
