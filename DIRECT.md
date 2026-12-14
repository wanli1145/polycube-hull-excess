# A direct proof of the two-missing-cells assertion

This supplement uses the notation of [PROOF.md](PROOF.md) and gives a direct geometric proof of item 2 in [Sascha Kurz, §II.6, conjectures for dimension three](https://arxiv.org/pdf/2612.18485v1#page=70). The argument does not use a finite search.

Let $C\subset\mathbb Z^3$ be finite, nonempty and connected by unit coordinate steps. Put $P=C+[0,1]^3$, $n=\#C$, and let $B$ be the smallest axis-parallel box containing $P$. Write

$$
D=\operatorname{vol}(\operatorname{conv}P)-n,\qquad
m=6D,\qquad H=\operatorname{vol}(B)-n.
$$

**Claim.** If $n\ge5$ and $m=10$, then $H=2$. In particular, $n+2=abc$ for integers $a,b,c\ge2$.

[Kurz, PDF p. 65](https://arxiv.org/pdf/2612.18485v1#page=65) gives the converse existence construction. The extra bounds on $m=7,13$ below record how the same argument applies to the other cases in [the classification](SPECTRA.md). All lengths of the three-dimensional box count unit cells. Planar rectangles of **sites** have side lengths one less than the corresponding rectangles of **cells**. We keep this distinction explicit below.

## 1. Layer accounting

Choose a vertical axis $z$. Translate so the occupied heights are $0,\ldots,h-1$. Connectivity ensures that none is empty. Let $C_i$ be the planar set of horizontal sites at height $i$, $Q_i=\operatorname{conv}C_i$, $Q=\operatorname{conv}C$, and $T_s$ the horizontal section of $Q+[0,e_z]$ at height $s$. Here $[0,e_z]$ is a unit vertical segment. Write $|A|$ for planar area, $w_x(A),w_y(A)$ for coordinate widths, and $I^2=[0,1]^2$. The intrinsic planar excess of a layer is

$$
D_i=|Q_i+I^2|-\#C_i.
$$

For $j=x,y$, project the sites onto $(j,z)$ and fill every integer row between its extreme sites. Let $E_j$ be the planar excess of this filled pattern, defined by the same area-minus-count rule. Put

$$
S=\sum_iD_i+E_x+E_y,\qquad
R_i=\int_i^{i+1} (|T_s|-|Q_i|)\,ds,\qquad
R=\sum_i R_i.
$$

Then $D=S+R$, as in §1 of PROOF.md. Indeed $T_s\supseteq Q_i$ in band $i$, and expanding $T_s$ by $I^2$ gives the corresponding section of $\operatorname{conv}P$. The elementary identity

$$
|A+I^2|=|A|+w_x(A)+w_y(A)+1
$$

follows by adding one horizontal and one vertical segment in succession. Subtract the identity for $Q_i$ from that for $T_s$ and integrate. The area differences give $R$. The integrated width differences for coordinate $j$ give $E_j$, since filling row $i$ of the projection produces exactly $w_j(Q_i)+1$ sites and leaves its convex hull unchanged. In particular all terms are nonnegative and $S$ is a half-integer.

Throughout the proof we consider $m=7,10,13$. A side of length one would make $D$ a planar half-integer, impossible for these values. Thus every side has length at least two.

### 1.1. Planar costs and equality in the row count

For any finite planar set of lattice sites with hull $A$, let $g$ be the number of lattice sites of $A$ omitted by the set. Write $D_{\rm pl}$ for its planar excess. By Pick's theorem and the area expansion above,

$$
2D_{\rm pl}=2g+\sum_e
\bigl(|\Delta x_e|+|\Delta y_e|-\gcd(|\Delta x_e|,|\Delta y_e|)\bigr).
\tag{1}
$$

For a segment count the edge twice, and for a point the sum is empty. An axis-parallel edge contributes zero. A sloping edge contributes at least the larger of its two coordinate changes in absolute value. Hence zero excess means a complete rectangle, allowing a single row or column. Excess $1/2$ means precisely a complete rectangle of at least $2\times2$ sites with one corner site missing. To see this, equality in (1) at value one gives $g=0$ and exactly one sloping edge, of changes $(\pm1,\pm1)$. All other edges lie on the four supporting lines of the bounding rectangle. The sloping edge cuts off one unit corner triangle, possibly leaving a support face of length zero.

We need a little more detail on the row count from PROOF.md. Consider any pattern without empty rows, in coordinates $(x,z)$, with positive horizontal span. For its convex hull, the heights where the leftmost box coordinate occurs form a closed interval with integral endpoints. The heights missing that extreme lie below or above this interval. The same holds at the right. The total number of missing extreme incidences, counting a row twice if both are absent from the hull, is the total vertical variation of the nonvertical edges. This follows by subtracting the lengths of both vertical faces from twice the height. Formula (1) pays at least this much. Any remaining incomplete row omits a lattice site of the hull and can be charged to $g$. Thus the number of incomplete rows is at most $2D_{\rm pl}$.

If equality holds, then $g=0$, no row misses both extremes, and each sloping edge satisfies

$$
|\Delta x|=\gcd(|\Delta x|,|\Delta z|).
\tag{2}
$$

Indeed if $g>0$, the term $2g$ pays strictly more than the number of rows that could require a charge to $g$. The other assertions follow from equality in the edge bound. In particular the incomplete rows form end intervals. A single incomplete row loses exactly one site at one end, by the $1/2$ classification. If there are exactly two incomplete rows, one at each end with a complete row between them, each loses one site, since the sloping edge at each end has height one. If instead they are at the same end with a complete row immediately inside them, the losses, read from the interior outwards, are $(1,1)$ or $(1,2)$ on the same side. Indeed whichever extreme is absent in the inner incomplete row is still absent in the outer one. Along this boundary the total vertical change is two. It is covered either by two height-one edges moving one unit each, or by one height-two edge moving one or two units by (2). In the latter case the intermediate integer row begins at the first lattice point inside the boundary. The assertions apply equally after exchanging the horizontal coordinates.

Call a three-dimensional layer full if it fills the corresponding slice of $B$. Let $f$ count the other layers in the chosen direction. A layer with smaller horizontal span in either coordinate gives an incomplete row of at least one filled projection. A layer of full span that is incomplete costs at least $1/2$ in $D_i$. Therefore

$$
f\le 2S.
\tag{3}
$$

If equality holds, each incomplete layer is exactly one of the following types.

- It has full span and is missing just one corner.
- It is a complete rectangle in its own span and is shorter in precisely one coordinate.

Indeed the sum of the number of nonrectangular layers and the two incomplete-row counts bounds $f$ from above and is at most $2S$. Equality precludes double counting and forces equality in every planar bound used. In particular the row descriptions just proved apply to each projection.

### 1.2. Mixed areas and a lower bound in a single band

Use the mixed area $V$ normalized by

$$
|(1-t)A+tU|=(1-t)^2|A|+2t(1-t)V(A,U)+t^2|U|.
$$

For polygons this quadratic identity follows by ordering the edge directions of both summands together. For positive coefficients, each vertex of the sum in that fixed order is a linear combination of a vertex from each summand. The polygon area formula is then quadratic in the coefficients. The pure square terms follow by setting one coefficient to zero, and the cross term defines the symmetric mixed area. Segments and points follow by taking limits.

We recall the polygon formulas used in [Kurz, Lemma L and the proof for $m=8$](https://arxiv.org/pdf/2612.18485v1#page=62). If $A$ is a polygon of positive area and lattice edges, then

$$
2V(A,U)=\sum_e h_U(N_e),
\tag{4}
$$

where $h_U(v)=\max_{u\in U}v\cdot u$ and $N_e$ is the outward normal obtained by rotating the oriented edge vector through a right angle, of length equal to the edge length. This identity follows by differentiating $|A+tU|$ at zero. After translating $U$ to contain the origin, each edge sweeps a strip with first-order area $t h_U(N_e)$, and the corners contribute only second-order terms. Translation adds zero to the sum of supports because the normals sum to zero. For a segment $A$ with direction vector $v$ joining its endpoints, $2V(A,U)$ is the width of $U$ in direction $v^\perp$, with the normal of length $|v|$. This follows by sweeping $U$ along the segment. For a point the mixed area vanishes. In particular, for a rectangle of widths $r,s$,

$$
2V(A,U)=r w_y(U)+s w_x(U).
\tag{5}
$$

The formula also holds for a degenerate rectangle. Mixed area is symmetric and monotone in each argument. Monotonicity follows by comparing the derivatives at zero for nested summands. If $A\subsetneq U$ are lattice polygons and $A$ has positive area, some supporting edge of $A$ sees a strictly larger support in $U$. Hence $V(A,U)-|A|\ge1/2$ by (4). Also $|U|-|A|\ge1/2$. If $A$ is a nontrivial lattice segment and $U$ is a lattice polygon of positive area, $V(A,U)\ge1/2$ by the segment formula.

Let adjacent site hulls be $A,A'$ and $U=\operatorname{conv}(A\cup A')$. At the common boundary of their bands the section of $Q+[0,e_z]$ contains $U$. Across the band of $A$, at fraction $t$ directed towards this boundary, it contains $(1-t)A+tU$. Integration gives the lower bound

$$
R_i\ge c(A,U),\qquad
c(A,U)=\frac{|U|-|A|+V(A,U)-|A|}{3}.
\tag{6}
$$

If $r$ consecutive layers have identical site hull $A$, the whole run contributes at least $r c(A,U)$ towards a chosen neighbor at one end. Interpolate from the other end over length $r$. We add bounds only on disjoint bands or runs. In particular a proper enlargement to a positive-area lattice polygon costs at least $1/3$ for any nonpoint $A$. A point facing such a polygon costs at least $1/6$.

If the only two runs have hulls $A\subseteq U$, the cost of the $A$ run is exactly $r c(A,U)$ and the $U$ run has zero cost. Indeed the hull consists of the prism over $U$ and the convex interpolation from $U$ to the outer face $A$ of the smaller run. One can check this directly by taking sections of the convex hull of the two prisms. Because of nesting, using a point of $U$ farther from the common face cannot enlarge any section in the smaller run.

### 1.3. The residual value $R=1/6$

The horizontal projection of $Q$ has positive area. Connectivity and both positive horizontal spans imply that there is a step along each horizontal axis. If all $Q_i$ have area zero, expansion by the vertical segment gives

$$
R=\operatorname{vol}(Q)+|\pi_{xy}Q|\ge1/2.
$$

Suppose $R=1/6$. There must therefore be a positive-area layer. Two adjacent positive-area layers have identical hulls, since a difference would cost at least $1/3$ on one side by (6). A nontrivial segment cannot be adjacent to a positive-area layer for the same reason. The positive-area layers cannot fill the entire height, since then all hulls would coincide and $R=0$.

Each maximal run of positive-area layers thus meets a singleton at some boundary. The singleton receives at least one third of the area of the neighboring polygon. It uses the entire $1/6$, and the polygon must have area $1/2$. Every band of zero site-hull area contributes strictly positively, even if distant from a positive-area layer. Indeed $Q+[0,e_z]$ is three-dimensional and every section strictly between its extreme heights has positive area, by interpolation with an interior ball. Hence there is exactly one singleton and no additional zero-area band.

Each positive-area layer has a lattice triangle of area $1/2$ as hull, so has exactly three sites by Pick's theorem and costs at least $1/2$ in $D_i$. The singleton gives an incomplete row in each filled projection, costing at least 1 in total. If there are $p$ positive-area layers, we have proved

$$
R=1/6\quad\Longrightarrow\quad n=3p+1,\qquad S\ge1+p/2,\qquad p\ge1.
\tag{7}
$$

For $m=10$, the largest half-integer $S\le D$ is $3/2$. That value would give $R=1/6$ and $n\le4$. For $m=13$, the largest possible $S$ is 2, which would give $R=1/6$ and $n\le7$. Thus

$$
\begin{aligned}
m=10,\ n\ge5 &\ \Longrightarrow\ S\le1,\ f\le2,\\
m=13,\ n>7 &\ \Longrightarrow\ S\le3/2,\ f\le3.
\end{aligned}
\tag{8}
$$

### 1.4. A useful choice of direction and the exclusion of $m=7$

If every layer in every direction is a complete rectangle in its own span, the pattern is a box. Indeed two consecutive horizontal rectangles have a common projected site by connectivity. A vertical slice through it parallel to the $xz$-plane is rectangular, so the horizontal rectangles have the same $x$-range. The other vertical slice gives the same $y$-range. Repeating across the height proves the claim. Hence for any nonbox we can choose a direction with $\sum_iD_i>0$.

For $m=7$, $D=7/6$ and $S\le1$. Equality would violate (7). Choose a direction with $\sum_iD_i>0$. Necessarily $S=1/2$, both projection costs vanish, and there is just one layer missing one corner. All other layers are full. This gives $H=1<D$, although $\operatorname{conv}P\subseteq B$ implies $D\le H$. Thus $m=7$ is impossible, in agreement with [Kurz, PDF p. 63](https://arxiv.org/pdf/2612.18485v1#page=63).

## 2. A direct proof for $m=10$

Suppose $n\ge5$. We have $H\ge\lceil D\rceil=2$. Assume for a contradiction that $H\ge3$. Choose a direction with $s_0=\sum_i D_i>0$. By (8), $s_0$ is 1 or $1/2$.

For this section the symbols below denote **site hulls**. The full horizontal layer has $a\times b$ sites, with $a,b\ge2$. Put

$$
G=[0,a-1]\times[0,b-1].
$$

A layer of full span missing just one corner has hull $K$, equal to $G$ minus a unit corner triangle of area $1/2$ (retaining its diagonal). A layer missing the entire first row of $a$ sites has hull $T=[0,a-1]\times[1,b-1]$, possibly a segment. We allow coordinate permutations and reflections. For later use, (5)–(6) give

$$
c(K,G)=1/3,\qquad c(T,G)=(a-1)/2.
\tag{9}
$$

Indeed $V(K,G)=|G|$ since the widths agree, while $|G|-|T|=a-1$ and $V(T,G)-|T|=(a-1)/2$. When the deleted row contains the missing corner of $K$, we have $T\subset K$. In that case $V(T,K)=V(T,G)$ and

$$
c(T,K)=(a-1)/2-1/6.
\tag{10}
$$

If the row does not contain that corner, then $T$ contains the missing vertex, so $\operatorname{conv}(T\cup K)=G$.

**Case $s_0=1$.** Both projection costs are zero, so every layer has full span. Two layers of excess $1/2$ would give $H=2$. Otherwise a single exceptional layer has excess 1 and all others are full. Let $A$ be its site hull. Since the widths are unchanged, $|G|-|A|=H-1\ge2$ by the planar area expansion. It has a full neighbor and $V(A,G)=|G|$, so $R\ge 2(H-1)/3>2/3$. This contradicts $R=D-S=2/3$.

**Case $s_0=1/2$.** There is precisely one layer missing a corner of its own bounding rectangle. If the projection costs both vanish, then $H=1$. Thus $E_x+E_y=1/2$ and $R=2/3$. One filled projection is a rectangle minus a corner. Consequently one end layer has lost one entire row of $a$ sites, and every other layer has full span. All positions and coordinates can be reflected to use the notation above.

If the missing corner lies in the shortened layer itself, its site hull $A$ is $T$ with a further corner cut off. It has a full neighbor. We have $|G|-|A|=a-1+1/2$ and $V(A,G)-|A|=(a-1)/2+1/2$. Consequently $R\ge c(A,G)=(3a-1)/6\ge5/6$.

Otherwise the two exceptional layers have hulls $T,K$. If they are separated by full layers, each has a full neighbor. If they are adjacent and $T\not\subseteq K$, their common interface contains $G$. In either situation (9) gives

$$
R\ge (a-1)/2+1/3\ge5/6.
$$

We are left with adjacent $T\subset K$. Formula (10) already exceeds $2/3$ when $a\ge3$. For $a=2$ it equals $1/3$. With only two layers this is the exact value of $R$ by the nested-run formula, so there must be at least one full layer on the other side of $K$.

The order is now $T,K,G$. Their first two bands give at least $1/3$ each by (9)–(10). The first bound is strict. To see this, place the three site layers at $z=-1,0,1$, with the missing corner of $K$ at the origin. The midpoint of $(0,1,-1)$ and $(0,0,1)$ lies in the section at $z=0$ and has horizontal coordinates $(0,1/2)$. It lies outside $K$, which satisfies $x+y\ge1$. Thus the interface strictly contains $K$ and gains positive area, since $K$ is two-dimensional. Using the larger interface in (6) strictly increases the first bound by area monotonicity and mixed-area monotonicity. This contradicts $R=2/3$ and proves $H=2$.
