# Compression, enumeration and three small values of the excess

This note continues the [layer argument](PROOF.md). We count nonempty face-connected sets of lattice sites up to translation, keeping the coordinate axes labelled. We always use the tight bounding box, with side lengths measured in cells. Recall that $D$ is hull volume minus cell count and $H$ is box volume minus cell count.

## 1. A finite description at every fixed excess

**Theorem.** Fix the dimension $d$ and excess $D$. There is a finite, effectively enumerable set of patterns $K$, called cores, such that the generating series over all patterns $C$ of this excess is

$$
\sum_C u^{H(C)} \prod_{i=1}^d x_i^{b_i(C)}
=\sum_K u^{H(K)} \prod_{i=1}^d
\frac{x_i^{b_i(K)}}{(1-x_i)^{r_i(K)}}.
$$

Here $b_i$ is the side length and $r_i$ counts maximal nonempty runs of full layers perpendicular to axis $i$. Each core satisfies

$$b_i(K)\le 2\lfloor 2D\rfloor+1,\qquad r_i(K)\le 1+\lfloor D\rfloor.$$

**Proof.** Collapse each maximal run of full layers to a single full layer. By the slab argument in [§3](PROOF.md#3-compression-and-finite-check) this preserves connectivity, $D$ and $H$. Conversely a full layer can be repeated arbitrarily, by applying that argument to the expanded pattern. To see connectivity explicitly, collapsing sends an edge to an edge or a point. When expanding, the new full slab is connected and meets all the previous attachments on its two faces.

A collapse leaves the full or incomplete status of every transverse layer unchanged. Every removed site lies in a full layer, and every missing site survives. In fact a collapse acts by a nondecreasing map on just one coordinate of the sites, identifying the positions in each full run. These coordinate maps commute since the transverse run positions do not change. The same reasoning applies to expansions. Thus the core is unique, and the lengths of its full runs in the original object recover all expansion parameters, even if a side collapses to length one.

Between two successive full runs lies at least one missing cube contained in the hull, by interpolation. The intervening gaps on one axis yield disjoint unit interiors, giving $r_i-1\le D$. Full layers in a core are isolated. With at most $\lfloor 2D\rfloor$ incomplete layers by [§1](PROOF.md#1-the-cost-of-incomplete-layers), its side length satisfies the asserted bound. Enumerating subsets of these finite boxes, retaining precisely the connected spanning patterns of excess $D$ with isolated full layers, gives all cores. Each full layer contributes a geometric series for its number of extra copies. This proves the formula.

In particular, the cell counts form exactly the finite union over cores of the sets

$$
\left\{\prod_i (b_i(K)+t_i)-H(K)\ :\ t_i\in\mathbb Z_{\ge0},\quad t_i=0\text{ if }r_i(K)=0\right\}.
$$

For a prescribed number of holes, the count in a box is eventually polynomial in its side lengths, of degree at most $\lfloor D\rfloor$ in each variable. Indeed a factor with $r_i>0$ has coefficient $\binom{t_i+r_i-1}{r_i-1}$ at length $b_i+t_i$, and a factor with $r_i=0$ is supported at just one length. The assertion concerns translation classes. Reflections and coordinate permutations are used only to speed up the checks below.

## 2. Application in dimension three

Put $m=6D$. We obtain the following proposed classification. In the table all factors are integers at least two.

| $m$ | Range | Necessary and sufficient condition for existence |
|---|---|---|
| 10 | $n\ge5$ | $n+2=abc$ |
| 11 | $n\ge7$ | $n+2=abc$ or $n+3=2bc$ or $n\equiv2\pmod6$ |
| 13 | $n\ge7$ | $n\equiv0\pmod4$ or $n\equiv1\pmod6$ |

The sufficient directions are the [constructions of Kurz, §II.6, PDF pp. 65–66](https://arxiv.org/pdf/2612.18485v1#page=65). The necessary directions are asked for in [item 1, PDF p. 70](https://arxiv.org/pdf/2612.18485v1#page=70). For $m=10$ the stronger conclusion $H=2$ is proved separately in [§§2–3](PROOF.md). We give the reduction for the other two values here.

### A bound for each slicing direction

For $m\in\{7,10,11,13\}$ all three side lengths are at least two, since a one-layer object has half-integral excess. Choose any axis. With the notation of the splitting identity let $S=\sum_iD_i+\sum_jE_j$. It is a nonnegative half-integer. Give a nonempty layer the integer cost

$$
w_i=2D_i+\#\{\text{horizontal coordinates in which the layer fails to span the box}\}.
$$

The planar observation applied to each filled projection gives $\sum_i w_i\le 2S$. Exactly the full layers have cost zero. Notice that the sum of the individual costs is a stronger filter than the number of incomplete layers alone.

The exceptional remainder $R=1/6$ is quite restrictive. The geometric argument of [§2](PROOF.md#2-an-improvement-when-6d--10) up to its final budget calculation applies verbatim. There must be a single one-site layer and $q\ge1$ other layers, each the three sites of a triangle of area $1/2$. Thus

$$n=1+3q,\qquad S\ge 1+q/2.$$

In this case there is no full layer on any axis. The displayed layers have too few sites, and any full transverse layer would meet the singleton layer in at least two sites.

For $m=7$ this exception is impossible. Otherwise $S\le1/2$ and each axis has at most one incomplete layer, giving $H\le1<D$. Hence $m=7$ never occurs. For $m=11$ one always has $S\le3/2$. For $m=13$ either $S\le3/2$ or the exception gives $n\le7$, which in our range means $n=7\equiv1\pmod6$. We have therefore dealt with every case in which the sum of costs on some axis might exceed three.

### Why the search stops at four

For $m=11$ we have $H\ge2$. If $H=2$, the volume of the box is $n+2=abc$ as desired. For $m=13$ we have $H\ge3$. Assume from now on that $H\ge3$.

Full layers on an axis must be consecutive. Otherwise insert a missing cell in the first nonfull layer after one full run and before the next. The cell touches a full layer and is contained in the hull. The new pattern has $H'\ge2$ and $m'=5$ or $7$ respectively. The former has $H'\le\lfloor 2D'\rfloor^3=1$, and the latter was just ruled out.

Collapse the full runs. The core has at most one full layer per axis, and at most three others. Its sides are at least two since $m$ is unchanged. Reapplying the cost bound to the core is legitimate even though the cell count may have decreased. The exceptional $R=1/6$ configuration has no full layer anywhere, so cannot arise from a nontrivial collapse. Connectivity and three nontrivial spans require at least four sites, since a spanning tree must have an edge in each coordinate direction.

### Exact check and interpretation

The [checker](checks/spectra.py) sorts the sides, then tries all nonempty horizontal masks of cost at most three. For each mask the cost uses twice the area of its site hull plus twice the sum of its two coordinate widths plus two minus twice its cardinality, followed by the two span penalties. A stack has total cost at most three, at most one full layer, and consecutive masks overlap because the pattern is connected. The same cost and fullness tests apply on both other axes, where an empty mask is forbidden. We check connectivity and $H\ge3$, and group by reflections and permutations of equal axes. For each orbit the hull volume is the volume of the site hull plus the three projected areas plus $a+b+c-2$, by segment expansion.

There are 93,040 initial stacks, 580 labelled configurations after filtering and 47 orbits. The table lists every orbit type with the indicated target values, including $m=10$ as a check. A plus permits any nonnegative increase of that length, independently. Every other length is fixed.

| $m$ | Core sides | $H$ | Orbits |
|---|---|---:|---:|
| 10 | 2, 2, 2 | 4 | 2 |
| 11 | 2, 2, 2 | 3 | 1 |
| 11 | 2, 2, 3+ | 3 | 1 |
| 11 | 2, 2+, 3 | 4 | 1 |
| 11 | 2, 2+, 3+ | 3 | 2 |
| 11 | 2, 3+, 3+ | 3 | 1 |
| 13 | 2, 2, 3 | 5 | 1 |
| 13 | 2, 2, 3+ | 4 | 4 |
| 13 | 2, 2+, 3 | 5 | 2 |

For $m=11$, three holes give $n+3=2bc$ and four give $n=6b-4$. For $m=13$, four holes give $n=4c-4$ and five give $n=6b-5$ (including the fixed case $n=7$). These are precisely the required implications. In particular, allowing an unmarked side to grow would invalidate the argument.

## 3. Leading terms in large boxes

The degree bound of §1 can be attained simultaneously in all variables. Let $d\ge2$, $k\ge0$ an integer, $L=(L_1,\ldots,L_d)$ the prescribed lengths, and $N=\prod L_i$. Set $u=1$ in the series. As all the sides become large, the top homogeneous part of the resulting counting polynomial is

* $N^k/k!$ at $D=k$,
* $2^d N^k/k!$ at $D=k+1-1/d!$.

For $k<D<k+1-1/d!$ the degree in each variable is at most $k-1$, with a negative bound meaning the polynomial vanishes.

To see this, let $A=\operatorname{conv}(C)\cap\mathbb Z^d$ and $j=|A\setminus C|$. Adding these sites does not change the hull, so $D(A)=D-j\ge0$. In each direction a missing site between full runs belongs to $A$, proving $r_i-1\le j$. In particular $j\le k$. If $j=k$ then $D(A)<1$. The set $A$ still has no empty internal layers in any direction. The layer argument uses only this property, so $H(A)\le1$. If $H(A)=0$ then $D(A)=0$. Otherwise the sole missing site must be a box corner, since every noncorner is a midpoint of two other box sites. With all lengths at least two this corner deletion cuts a unit coordinate simplex of volume $1/d!$ from the solid hull. Indeed the truncation leaves exactly the other box vertices and the points one step along each edge from the missing corner, all supplied by retained cells. Thus $D(A)=1-1/d!$. This proves the strict intermediate bound for all cores contributing to the eventual polynomial, since these can be expanded to arbitrarily large sides without changing their run counts.

In the two stated endpoint cases there are respectively one or $2^d$ choices for $A$ when $j=k$. Each permits at most $\binom{N}{k}$ deletions. It permits $(1-o(1))N^k/k!$ valid deletions as well. Choose $k$ interior sites at distance at least two from the box boundary and at pairwise maximum-norm distance at least three. The excluded boundary has size $o(N)$ and each prior choice excludes a bounded number of sites. Each deleted site remains in the site hull by the midpoint property. Connectivity persists because the original box with at most one corner deleted is connected, and paths can detour around each deletion within its own $3\times\cdots\times3$ neighborhood minus its center, connected for $d\ge2$. These families are disjoint because saturation recovers $A$.

For $j<k$ the number of choices for $A$ stays bounded independently of the large lengths. Indeed $A$ has a full layer on every axis by the layer bound, and every layer between two full layers is full by convexity of its site hull and saturation. It thus has one full run on every axis. Collapse these runs to obtain bounded side lengths, using the same coordinate maps as in §1, which do not require connectivity for this step. At prescribed lengths the collapsed pattern determines $A$ uniquely. Deleting fewer than $k$ sites from these finitely many choices contributes $O(N^{k-1})$ for $k>0$. Since the degree in each variable is at most $k$, the only possible monomial of total degree $dk$ is $N^k$. The asymptotics just proved give its coefficient.
