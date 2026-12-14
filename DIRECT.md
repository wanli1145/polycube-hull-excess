# Three small convex-hull excesses of polycubes

This supplement uses the notation of [PROOF.md](PROOF.md) and gives direct geometric arguments for items 1 and 2 in [Sascha Kurz, §II.6, conjectures for dimension three](https://arxiv.org/pdf/2612.18485v1#page=70). This is an AI-assisted working draft for independent review. The argument does not use a finite search.

Let $C\subset\mathbb Z^3$ be finite, nonempty and connected by unit coordinate steps. Put $P=C+[0,1]^3$, $n=\#C$, and let $B$ be the smallest axis-parallel box containing $P$. Write

$$
D=\operatorname{vol}(\operatorname{conv}P)-n,\qquad
m=6D,\qquad H=\operatorname{vol}(B)-n.
$$

We prove the following statements, with all factors in the factorizations taken to be integers at least two.

1. If $n\ge5$ and $m=10$, then $H=2$. In particular, $n+2=abc$ for integers $a,b,c\ge2$.
2. If $n\ge7$ and $m=11$, then $n+2=abc$, or $n+3=2bc$, or $n\equiv2\pmod6$.
3. If $n\ge7$ and $m=13$, then $n\equiv0\pmod4$ or $n\equiv1\pmod6$.

[Kurz, PDF pp. 65–66](https://arxiv.org/pdf/2612.18485v1#page=65) gives the converse existence constructions. We also check the constructions at the end. All lengths of the three-dimensional box count unit cells. Planar rectangles of **sites** have side lengths one less than the corresponding rectangles of **cells**. We keep this distinction explicit below.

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

In §§1–5 we consider $m=7,10,13$. Section 6 treats $m=11$ using the same tools. A side of length one would make $D$ a planar half-integer, impossible for these values. Thus every side has length at least two.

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

For this section and §3 the symbols below denote **site hulls**. The full horizontal layer has $a\times b$ sites, with $a,b\ge2$. Put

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

## 3. Three incomplete layers when $m=13$

Since $H\ge3$ and $n\ge7$, the box volume is at least ten. Choose a side of length $h\ge3$ as the vertical axis. If $S=2$, then $R=1/6$. By (7) we have $n=7$ and exactly two triangular layers and a singleton. Both projection costs must equal $1/2$ since the triangles use at least one unit of $S$ in total. Each filled projection therefore lacks exactly one corner. Its singleton row must be at an end, and its full row length must be two. Thus the box is $2\times2\times3$ with $H=5$, giving the required residue. Otherwise $S\le3/2$ and there are at most three incomplete layers.

In this section suppose $f=3$. Then $S=3/2$, $R=2/3$ and (3) is an equality. We use the equality classification of §1.1. Write $q$ for the number of full-span layers with one corner missing. The other $3-q$ incomplete layers are rectangles shortened in exactly one coordinate. We refer to the two types by $K$ and $T$ respectively, permitting different positions of the missing corner or row. The two formulas (9) and (10) apply to a shortening by one row. In particular a one-row shortening facing a full layer or a layer of type $K$ costs at least $1/3$ on the shortened side. Equality requires removal of a row of length two containing the missing corner of the neighboring $K$.

**Case $q=3$.** Partition the corner layers into maximal consecutive runs of identical hulls. If all layers have the same hull, $R=0$. Otherwise each such run has a neighbor which is full or missing a different corner. In either case the common interface contains $G$. Each run therefore costs at least $1/3$ times its length by (9) and the run bound. Their total cost is at least 1, a contradiction.

**Case $q=2$.** The sole shortened layer is at an end and loses one row. If there is any full layer, each run of corner layers can be directed towards a full layer or a different corner layer. Indeed the shortened layer occupies just one end, so it cannot be the only neighbor of a run unless that run fills the entire remaining height. With no full layer, two distinct corner layers can likewise be directed towards each other. In these cases the corner layers together cost at least $2/3$, and the shortened layer costs at least $1/3$ in addition.

The remaining order is $T,K,K$ with the same corner missing twice. If $T\not\subseteq K$, the first interface contains $G$ and (9) already gives at least $5/6$ on the first two bands. If $T\subset K$, the exact nested-run formula gives $R=(a-1)/2-1/6$. Equality to $2/3$ would require $3(a-1)=5$, which is impossible.

**Case $q=1$.** There are two shortened rectangular layers. If the two projection costs equal $1/2$ each, both shortened layers are end layers and must be at opposite ends by the absence of double counting. If only one projection has positive cost, the two shortened layers are either at opposite ends or together at the same end, by §1.1.

When they are at opposite ends, each loses one row and costs at least $1/3$ facing its inward neighbor. Since $R=2/3$, both neighbors must be the unique $K$, and both deleted rows have length two and contain its missing corner. Thus $h=3$. After exchanging coordinates the full layer size is $2\times b$. Each shortened layer contains $2b-2$ sites, even if the two shortening directions differ, since in that event $a=b=2$. Consequently

$$
n=2(2b-2)+(2b-1)=6b-5\equiv1\pmod6.
$$

When the two shortened layers are at the same end, they lose widths $(1,2)$ or $(1,1)$ from the interior outwards. In the first case the outer rectangle loses a further row relative to the inner rectangle. By (9) applied to this pair its contribution is at least $(a-1)/2\ge1/2$, where $a$ is the row length. The inner rectangle costs at least $1/3$ facing the next layer inward. This is too much. In the second case the identical pair costs at least $2/3$ by the run bound. Equality requires a neighboring $K$ and row length two. There can be no further full layer, since then $K$ would have a full neighbor and would cost another $1/3$. Again $n=6b-5$.

**Case $q=0$.** If all shortenings are along the same coordinate, every layer contains the entire interval in the other horizontal coordinate as a product factor. The whole solid is a planar pattern times an integer-length interval, so $6D$ is a multiple of 3. Thus both projection costs are positive and they split as $1/2$ and 1.

The first projection has one shortened row at an end. The second projection has two shortened rows, necessarily at the other end, because the first end is occupied and no layer can be counted twice. They have losses $(1,1)$ or $(1,2)$ from the interior outwards. If any full layers separate the two ends, the nearest shortened layer at each end faces a full one and costs at least $1/2$. Otherwise the single shortened layer meets the inner layer of the pair directly. These two rectangles are incomparable because each has full span in a coordinate where the other is shorter. Each is at least a nontrivial segment, and their joint hull has positive area. Indeed if both are segments then they run in perpendicular directions. Thus (6) costs at least $1/3$ in each of these two bands. For losses $(1,1)$ the second of these costs applies to a run of length two. For losses $(1,2)$ the outer band contributes at least another $1/2$ by (9). Both alternatives exceed $2/3$.

We have proved that $f=3$ forces the claimed residue. It remains to consider at most two incomplete layers.

## 4. One cap or two opposite caps when $m=13$

Now $f\le2$ and $h\ge3$, so at least one full layer exists. All full layers are consecutive. Otherwise one could add a missing site in the first incomplete layer between two full ones. Its entire cell lies inside the original convex hull by interpolation between the full layers. Its neighbor in the preceding full layer preserves connectivity. The new value would be $m=13-6=7$, excluded in §1.4. Thus all incomplete layers lie at the ends of the full block. We call these layers caps. There is at least one cap since a box has $m=0$.

**Change of planar convention.** In §§4–5 we work with **cell hulls**, the sets $Q_i+I^2$. Write $F=[0,a]\times[0,b]$ for the full face of cells. For a cap with cell hull $X$ and $N_X$ cells, let $r,s$ be the widths of $X$ and put

$$
u=a-r,\qquad v=b-s,\qquad k=rs-N_X,\qquad d_X=2(|X|-N_X).
$$

Here $k$ counts missing sites in the cap's own rectangular span. The planar result in §1.1 gives $d_X=0$ exactly when $k=0$, and $d_X=1$ exactly for one missing corner in a rectangle of at least $2\times2$ cells. Also $d_X\le2k$ since $|X|\le rs$.

For a cap adjoining a full block at one end, its unit band in the hull interpolates between $F$ and $X$. This follows by taking the convex hull of the full prism and the outer face $X$, since $X\subseteq F$. Its contribution to $m$ is

$$
\begin{aligned}
g_F(X)
&=2\bigl(|F|+V(F,X)+|X|\bigr)-6N_X\\
&=2ab+as+br-4N_X+d_X\\
&=d_X+4k+3(us+vr)+2uv.
\end{aligned}
\tag{11}
$$

The first line integrates the mixed-area polynomial over a unit height. The second uses (5). If there is one cap at each end, their contributions add. Indeed the full block separates the two caps. Every segment crossing a full face meets its plane inside that face, so convexification on either side gives exactly the same sections as global convexification.

### 4.1. Small values of the cap cost

Let $J=3(us+vr)+2uv$. We first list its small possibilities for $a,b\ge2$.

- When $u=v=0$, $J=0$.
- When exactly one dimension shrinks, say $u>0$ and $v=0$, we have $s=b\ge2$ and $J=3us\ge6$. Values at most 10 are 6 or 9, obtained by deleting one line of respectively two or three cells.
- When both dimensions shrink, $u,v,r,s\ge1$ and $J\ge8$. The only value at most 10 is 8, attained when all four integers are 1. Indeed with $u=v=1$ the value is $3(r+s)+2$, and with $uv\ge2$ it is at least $3(1+2)+4=13$.

If $k=1$, then $d_X=1$ or 2, so $d_X+4k$ is 5 or 6. If $k\ge2$ then $d_X\ge2$ and $d_X+4k\ge10$. Consequently every incomplete cap has cost at least 5, and cost 7 is impossible. Cost 5 means a missing corner of the full face. Cost 8 requires $k=0$ and $J=8$, so the full face is $2\times2$ and the cap is a single cell.

For cost 13, we examine the same alternatives.

- If $k\ge3$, then $d_X+4k\ge14$.
- If $k=2$, then $J\le3$ and therefore $J=0$. But $d_X\le4$ yields $d_X+4k\le12$.
- If $k=1$, then $J$ must be 7 or 8. The former is impossible. The latter would require $r=s=1$, which cannot contain a missing cell in a nonempty cap.
- If $k=0$, then $J=13$. Exactly one shrinking dimension gives a multiple of 3. With both shrinking, $uv=1$ would require $3(r+s)=11$. For $uv\ge2$ the lower bound of 13 is attained only when $uv=2$, $u+v=3$ and $r=s=1$.

Thus a single cap of cost 13 is a single cell on a $2\times3$ full face. With $t\ge1$ full layers it gives $n=6t+1$. Two opposite caps of total cost 13 have costs 5 and 8, since each costs at least 5 and 7 is impossible. They consist of a three-cell corner-deleted layer and a singleton at the ends of a $2\times2$ block, giving $n=4t+4$.

## 5. Two caps at the same end when $m=13$

Write $K,L$ for the cell hulls of the inner and outer caps, and $C_K,C_L$ for their planar sets of sites. Put the last full face at height 0, the top of $K$ at height 1 and the top of $L$ at height 2.

### 5.1. Nesting and the exact middle section

We must have $C_L\subseteq C_K$. A missing site of the inner cap directly under an outer site would lie between two occupied sites at the same horizontal coordinates, one in the full layer and one in the outer cap. Its cell could be added inside the hull adjacent to the full layer, giving $m=7$. Moreover $C_K$ contains all lattice points of $\operatorname{conv} C_K$. Each omitted lattice point there could likewise be filled next to the full layer. Since $\operatorname{conv}C_L\subseteq\operatorname{conv}C_K$, any lattice point in $\operatorname{conv}C_L$ missing from $C_L$ would then be fillable next to the inner cap. Thus both site sets contain every lattice point of their own hulls.

If $C_K=C_L$, the hull interpolates from $F$ to $K$ across two equal bands of total height two. The total cap cost is $2g_F(K)$, an even integer. We may therefore assume $C_L\subsetneq C_K$ and write $\delta=N_K-N_L\ge1$. The lattice-point property implies strict inclusion of the site hulls and hence $L\subsetneq K$. For the last implication, a strict support inequality between the site hulls persists after adding the same square.

The middle section is exactly

$$
M=\operatorname{conv}\bigl(K\cup (F+L)/2\bigr),
$$

where $(F+L)/2$ denotes the set of pairwise midpoints. In fact above the full block we need only take the hull of $F$ at height 0, $K$ at height 1, and $L$ at height 2. The lower faces of the two caps are included by nesting, and the full block below height zero does not enlarge upper sections. A convex combination of the three faces at height 1 gives equal weights to the faces at 0 and 2, proving the section formula. On each of the two unit intervals the sections interpolate linearly in the Minkowski sense between the endpoint sections. For the lower interval, if the weights of the three faces are $\alpha,\beta,\gamma$, then $\alpha\ge\gamma$. Pair weight $\gamma$ of the bottom face with the top face, leaving a combination of points at heights 0 and 1. The upper interval follows by reversing this argument.

It follows by two integrations that

$$
\begin{aligned}
m&=g_F(K)+h(K,L)+\varepsilon,\\
h(K,L)&=3d_L+2\bigl(|K|-|L|+V(K,L)-|L|\bigr),\\
\varepsilon
&=4(|M|-|K|)+2\bigl(V(F,M)-V(F,K)\bigr)\\
&\hspace{3em}+2\bigl(V(L,M)-V(L,K)\bigr).
\end{aligned}
\tag{12}
$$

In detail, the two bands have six times their combined volume equal to $2(|F|+2|M|+|L|+V(F,M)+V(M,L))$. Subtract $6(N_K+N_L)$ and first replace $M$ by $K$ to get the first two terms in (12). The difference is exactly $\varepsilon$. This is nonnegative by inclusion and is strictly positive if $M\ne K$.

Since $L\subsetneq K$ are full-dimensional lattice polygons, (4) gives $2(V(K,L)-|L|)\ge1$. Also $2(|K|-|L|)=2\delta+d_K-d_L$. Hence

$$
h(K,L)\ge 2d_L+d_K+2\delta+1\ge d_K+3,
\qquad g_F(K)+d_K\le10.
\tag{13}
$$

For the inner cap, $k\ge2$ would give $g_F(K)+d_K\ge12$. When $k=1$, the lattice-point property forces the missing cell to be a corner. Indeed omission of a noncorner in a rectangle leaves its site hull unchanged. A one-dimensional interval missing a site in its own span also omits a point of its site hull. Thus $d_K=1$ and $J\le4$, which forces $J=0$. For $k=0$, the list in §4.1 leaves only a rectangle shortened by one line of length two or three, or a singleton on a $2\times2$ face. A singleton has no nonempty proper subset. We are left with a rectangular inner cap of cost 6 or 9, or an inner cap missing a corner of cost 5.

### 5.2. Rectangular inner cap

If both widths of $K$ are at least two, $h(K,L)$ is exactly the single-cap cost $g_K(L)$ with full face $K$. The list in §4.1 gives $h(K,L)\ge5$ and excludes 7. Cost 9 for $K$ is already too large. Cost 6 forces $h(K,L)\in\{5,6\}$ and thus $0<\varepsilon\le2$.

But $M\ne K$ implies that $(F+L)/2$ extends beyond a side of the rectangle $K$ by at least $1/2$, since the extreme coordinates of that midpoint set are half-integers. That side has length at least two. The triangle on the side with an apex at the protruding point has area at least $1/2$. Hence the area term of $\varepsilon$ is at least 2. The width of $M$ also increases in that coordinate, giving a strictly positive term from $V(F,M)-V(F,K)$ by (5). This contradicts $\varepsilon\le2$.

If one width of $K$ is one, the dimensions of $F$ are $p\times2$ and those of $K$ are $p\times1$, with $p=2$ or 3. Reflect so that $K$ lies along the lower side. The lattice-point property makes $L$ a $q\times1$ rectangle with $1\le q<p$. Now $g_F(K)=3p$ and $h(K,L)=3(p-q)$ by (11). The midpoint set extends $1/2$ above $K$ and its top edge has length $(p+q)/2$. Its horizontal interval is contained in that of $K$. The additional area of $M$ is precisely the trapezoid above $K$ with bases $p,(p+q)/2$ and height $1/2$, equal to $(3p+q)/8$. Formula (5) gives $2(V(F,M)-V(F,K))=p/2$ and $2(V(L,M)-V(L,K))=q/2$. Thus $\varepsilon=2p+q$ and $m=8p-2q$ is even, a contradiction.

### 5.3. Inner cap missing a corner

Reflect so the missing site is $(0,0)$. Then $K=F\cap\{x+y\ge1\}$, $d_K=1$ and $g_F(K)=5$. In particular $h(K,L)\le8$.

**Rectangular outer cap.** Here $d_L=0$. Since $K$ and $F$ have the same widths, $V(K,L)=V(F,L)$, and $|K|=|F|-1/2$. Thus $h(K,L)=g_F(L)-1$, so $g_F(L)\le9$. For a rectangular $L$ the possibilities in §4.1 are deletion of one full line of length $p=2$ or 3 from $F$, or a singleton on a $2\times2$ face. In the singleton case the two caps have three cells and one cell respectively. With $t$ full layers this gives $n=4t+4$ as desired. This is a necessary count only. It does not assert that every position of the singleton has the prescribed excess.

In the line-deletion case that line must contain the missing corner, since $L\subset K$. After exchanging horizontal coordinates, $L=[0,a]\times[1,b]$ and $a=p$. The midpoint rectangle is $[0,a]\times[1/2,b]$. Its convex hull with $K$ changes the diagonal boundary from the segment joining $(0,1),(1,0)$ to the one joining $(0,1/2),(1,0)$. The area gain is $1/4$, and the widths are unchanged. Both mixed-area differences in (12) vanish because $F,L$ are rectangles. Therefore $\varepsilon=1$ and $m=5+(3p-1)+1=5+3p$, which is 11 or 14.

**Nonrectangular outer cap.** By (13), $d_L+\delta\le3$. First suppose $L$ has the full widths of $F$. It misses at least two sites in this span, so $d_L\ge2$. Thus $d_L=2,\delta=1$, and equality is necessary in (13), with $h(K,L)=8$ and $\varepsilon=0$. But only one additional site has been lost from $C_K$, so at least one of $(1,0),(0,1)$ survives in $C_L$. Its midpoint with the origin of $F$ has coordinate sum $1/2$ and lies outside $K$. This forces $\varepsilon>0$.

Finally suppose that the outer span is smaller. Shrinking the full rectangle loses at least two sites, and nonrectangularity costs at least one further site in that span. Thus $N_L\le ab-3$, so $\delta\ge2$. The only remaining possibility is $d_L=1,\delta=2$. Again $h(K,L)=8$ and $\varepsilon=0$ are required. Exactly two sites are lost to the change of span, and one corner to the planar defect. Shrinking both dimensions would lose at least $a+b-1\ge3$ sites. Hence the change of span deletes one line of length two.

If either $(1,0)$ or $(0,1)$ remains in $C_L$, the same midpoint argument gives $\varepsilon>0$. Otherwise all three omitted sites are $(0,0),(1,0),(0,1)$. After a coordinate exchange $L$ therefore comes from deleting the row $y=0$ of length two and then the corner site $(0,1)$. Its lower horizontal edge on $y=1$ has length one, and its diagonal edge lies on $x+y=2$ with edge vector $(1,-1)$ up to sign. Against the larger polygon $K$ these two edges contribute one each to $2(V(L,K)-|L|)$ in (4). Indeed $\min_K y=0$ and $\min_K(x+y)=1$. Thus the final $+1$ in the first bound of (13) improves to $+2$, forcing $h(K,L)\ge9$. This last contradiction completes the necessity proof for $m=13$.

## 6. The intermediate value $m=11$

Take $n\ge7$. Again all sides have length at least two, and $H\ge\lceil11/6\rceil=2$. With $H=2$ we already have $n+2=abc$. Assume henceforth $H\ge3$. An omitted cell contained in the hull and touching the pattern by a face could be inserted while preserving connectivity, producing $m'=5$ and $H'\ge2$. This is impossible since (3) gives at most one incomplete layer on each axis for $D'=5/6$. Each missing cell must lie in the product of those incomplete positions, so $H'\le1$.

The box volume is at least ten. Choose a side of length $h\ge3$ as the vertical axis. Since $S$ is half-integral, $S\le3/2$ and $f\le3$. We use the site hulls of §3 for three incomplete layers, and the cell hulls of §§4–5 for caps.

### 6.1. Three incomplete layers

If $f=3$, equality holds in (3), with $S=3/2$ and $R=1/3$. The layer types and the lower bounds in §3 still apply. For clarity, the possibilities by the number $q$ of corner-deleted layers are as follows.

- For $q=3$ the remainder is zero for a constant stack and at least one otherwise.
- For $q=0$ a common shortening direction makes $m$ divisible by three. The two-direction case has remainder greater than $2/3$.
- For $q=1$ the two shortened layers cost at least $2/3$ in total. At opposite ends each costs at least $1/3$. At the same end an identical pair pays twice this minimum by the run bound, and a pair of different widths pays at least $1/2+1/3$.
- For $q=2$ the only remaining order up to reflection is $T,K,K$, with the two identical corner deletions and $T\subset K$. Indeed a full layer or two different corner cuts already force a cost of at least $2/3$ on the corner layers. If $T\not\subseteq K$, the common interface contains $G$ and the shortened layer alone costs at least $1/2$.

The exact nested-run formula gives $1/3=(a-1)/2-1/6$, so $a=2$. The cell count is $(2b-2)+2(2b-1)=6b-4\equiv2\pmod6$.

### 6.2. One cap or opposite caps

For $f\le2$ there is a full layer. The insertion argument forces all full layers to form a single block, as in §4. For a single cap we have $g_F=11$ in (11). If $k\ge3$ the cost is too large. If $k=2$, the cost from $d_X+4k$ is at least ten, so $J=0$ and $H=2$, already excluded.

For $k=1$ only $d_X=1$ and $J=6$ work, since $J=5$ is impossible. One row of length two and a corner of the smaller rectangle are missing, so the full face has size $2\times b$ after exchanging axes, and $n+3=2bh$. For $k=0$ we need $J=11$. Shrinking just one dimension gives a multiple of three, while $uv\ge2$ gives at least 13. Thus $u=v=1$ and $r+s=3$. This is a two-cell cap on a $2\times3$ face with $t\ge1$ full layers, giving $n=6t+2$.

For opposite caps the costs must be 5 and 6. The first is a single missing corner. The second either misses a single site in the full span, giving only two holes overall, or loses one line of length two. The latter again gives $n+3=2bh$.

### 6.3. Two caps at the same end

The insertion argument gives the same nesting and saturation as in §5.1. Identical caps would give even cost. Thus (12) and the first inequality of (13) apply, with the new consequence $g_F(K)+d_K\le8$. As before, a singleton inner cap has no nonempty proper subset. Only two cases remain.

**Rectangular inner cap.** It must be shortened by one row of length two, so $g_F(K)=6$. If both widths of $K$ are at least two, then $h(K,L)=g_K(L)\ge5$. Equality is required with $\varepsilon=0$. Cost 5 makes $L$ a rectangle with one corner missing relative to $K$, with the same coordinate spans. The midpoint set $(F+L)/2$ therefore extends half a unit beyond the shortened side of $K$, forcing $\varepsilon>0$. If a width of $K$ is one, the calculation in §5.2 gives the even value $8p-2q$.

**Inner cap missing a corner.** Here $g_F(K)=5$ and $d_K=1$, so $h(K,L)\le6$ and (13) gives $d_L+\delta\le2$. If the outer cap is nonrectangular, this forces $d_L=\delta=1$. Such a cap is missing one corner in its own span and exactly two sites relative to $F$. This is impossible. Full span would lose only one site, and reducing the span loses at least two even before the corner deletion.

For a rectangular outer cap, §5.3 gives $h(K,L)=g_F(L)-1$, so $g_F(L)\le7$. The only possible rectangle is the one missing a line of length two. Thus $H=1+2=3$ and $n+3=2bh$. This completes the last necessary direction.

### 6.4. The numbers of missing cells

The proofs give more information than the arithmetic conditions. Up to permutation of the side lengths, the possibilities for $m=11$ are the following.

- For $H=2$, the side lengths need only satisfy $abc=n+2$.
- For $H=3$ the box has size $2\times b\times h$.
- For $H=4$ the pattern consists of a full $2\times3\times t$ box with a pair of adjacent cubes on a $2\times3$ face along the side of length three. This includes the $T,K,K$ case of §6.1. Slice instead along the dimension of length $b$ perpendicular to the deleted row. All positions off that row are full, and the remaining position has the two sites retained by the identical $K$ layers.

No other $H$ occurs for $m=11$ in the stated range. For $m=13$, §§3–5 give either $H=4$ with box $2\times2\times c$, or $H=5$ with box $2\times3\times b$. Indeed the $f=3$ cases delete two rows of length two and a corner. In §4 the singleton on a six-cell face has five holes, and costs 5 and 8 on opposite ends give four. In §5 only the corner-deleted layer and singleton on a four-cell face survive. The exceptional $n=7$ case in §3 also fits this list.

## 7. Existence checks

For $m=10$, let $n+2=abc$ with $a,b,c\ge2$. Take the $a\times b\times c$ box and remove two opposite corner cells. The two end layers each have one corner missing, so they remain connected and have a common projected site. The intermediate layers, if present, are full. If $c\ge3$, each end costs 5 by (11). If $c=2$, the two end layers meet along a section containing the full face, since the convex hull of the two differently truncated rectangles contains all four vertices. Each of the two bands therefore has the same cost 5 by interpolation from that face to its outer end. This gives $m=10$ in either case.

For $m=11$ the following checks use the three constructions of Kurz.

- If $n+2=abc$, choose $c\ge3$, possible since $n\ge7$. Remove the sites $(0,0,0)$ and $(a-1,b-1,1)$. The first removal gives a cap of cost 5. The second site is a midpoint of the retained sites at heights 0 and 2 in its column, so its removal increases $m$ by 6. The two altered layers remain connected and share a projected site.
- If $n+3=2bc$, choose $b\ge3$. On the end of a $2\times b\times c$ box remove a row of length two and then a corner of the shortened layer. Formula (11) gives $1+4+6=11$.
- If $n=6t+2$, add a $1\times2$ rectangle on the $2\times3$ end of a $2\times3\times t$ box. The cap has $u=v=1$, $r+s=3$ and $k=0$, giving $m=11$.

For $m=13$ and $n=6t+1$ with $t\ge1$, take a $2\times3\times t$ box and add one cell on its $2\times3$ face. Formula (11) gives $3(1+2)+2\cdot1\cdot2=13$. For $n=4t+4$ with $t\ge1$, take a $2\times2\times t$ block, remove one corner from a new four-cell layer on one end, and place a single cell at the opposite end of the full block. Both added layers have neighbors in the block. Their costs are 5 and 8 by (11). This alternative placement realizes the same residue class as the two-layer construction of Kurz.

The residue conclusions concern the original cell count. The auxiliary fillings serve only to derive contradictions. The proofs do not require a search over bounded boxes.
