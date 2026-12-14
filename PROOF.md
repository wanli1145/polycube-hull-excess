# A layer bound and a finite reduction

## 1. The cost of incomplete layers

A layer consists of all sites at a specified integer value of one coordinate. It is full if it contains the entire corresponding layer of the bounding box, including its boundary sites. In the argument below a site is the lower corner of a closed unit cell. Overlaps of boundaries have measure zero.

**Planar observation.** For a planar lattice pattern with no empty horizontal row, at most $2D$ rows are incomplete, even without connectivity. Let $Q$ be its lattice-site convex hull. By Pick's formula and expansion by the unit square,

$$2D=2g+\sum_e\left(|\Delta x_e|+|\Delta z_e|-\gcd(|\Delta x_e|,|\Delta z_e|)\right),$$

where $g$ counts lattice points in $Q$ missing from the pattern. For a segment count the edge twice (or check directly by the lattice length); a point is immediate. The number of integer heights at which the leftmost box coordinate is absent from $Q$ equals the vertical span minus the length of the left face. Add the analogous count on the right. For positive width the sum is exactly the vertical variation on the nonvertical edges, since total vertical variation is twice the height. Each such edge pays at least its vertical variation in the formula. Any remaining incomplete row misses a lattice point of $Q$. Width zero is immediate. This proves the observation.

**Splitting the excess.** Choose a vertical coordinate $z$ with no empty layers, numbered $0,\ldots,h-1$. Put $Q=\operatorname{conv} C$ and let $Q_i$ be the convex hull of the horizontal sites in layer $i$. Let $T_s$ be the horizontal section of $Q+[0,e_z]$ at height $s$; it contains $Q_i$ for $i<s<i+1$. Write $D_i$ for the intrinsic excess of layer $i$ in its own dimension. For each horizontal coordinate $j$, let $E_j$ be the planar excess of the projection onto $(j,z)$ after filling each row between its two end sites. Filling does not change the planar convex hull.

For any nonempty compact convex $T$ in $r$ coordinates, the volume of $T+[0,1]^r$ is the sum of the volumes of its coordinate projections, including the empty projection of volume 1. Indeed, adding a unit segment increases volume by the volume of the orthogonal projection, by integration along lines. Iterate this identity, also for lower-dimensional $T$.

Apply the identity to $T_s$ and $Q_i$, subtract, then integrate in each band. Empty-projection terms cancel. The one-coordinate terms give exactly $E_j$, since the projected horizontal width at height $s$ is the width of the projected $T_s$ plus one, and the filled row has length the width of the projected $Q_i$ plus one. This gives

$$D=\sum_iD_i+\sum_j E_j+R,$$

where $R$ sums the integrated differences of all projections onto two or more horizontal coordinates. Every term is nonnegative by inclusion. In three dimensions specifically,

$$R=\sum_i \int_i^{i+1} (|T_s|-|Q_i|)\,ds.$$

Here the bars denote horizontal area.

Every nonbox pattern in any dimension has excess at least $1/2$, without assuming connectivity. In dimension one a gap costs at least one. In higher dimensions an empty internal layer costs at least one as well: interpolate two occupied unit cubes on opposite sides to get unit-area (or unit hyperarea) sections throughout the empty layer. Otherwise apply the splitting identity. A nonbox layer costs at least $1/2$ by induction. If all layers are boxes, a proper subbox layer leaves a row incomplete in at least one filled planar projection, costing at least $1/2$ by the planar observation.

For a face-connected pattern there are no empty internal layers. Layers missing a global extremum of a horizontal coordinate number at most $\sum_j 2E_j$ by the planar observation. Every other incomplete layer is a nonbox in its own span and costs at least $1/2$ in $D_i$. Thus in each direction the number of incomplete layers is at most $2(D-R)\le2D$. Each missing site has **every** coordinate in the corresponding set of incomplete layers. Taking the product proves the claimed bound.

For $d\ge2$ the constant in $H\le 2^d D^d$ is attained already by a planar rectangle minus one corner, with all further side lengths one. The exponent cannot decrease: start with one cube and take $t$ rounds of successive positive steps through the $d$ axes, retaining every site. Then $H=(t+1)^d-dt-1$. The hull lies in $0\le x_1\le t+1$ and $-2\le x_j-x_1\le1$ for $j>1$. Hence $D=O_d(t)$.

## 2. An improvement when 6D = 10

Assume $d=3$, $D=5/3$ and $n\ge5$. Every side has length at least two, since a one-layer pattern has half-integral excess. In any choice of vertical direction the sum of the first two terms of the splitting identity is half-integral by planar lattice area. We show it is at most 1, so there are at most two incomplete layers in that direction. The only larger possibility is $3/2$, with $R=1/6$.

The horizontal projection of $Q$ has positive area: connectivity and the two nontrivial horizontal spans give steps along both axes. If every $Q_i$ has area zero, then $R=\operatorname{vol}(Q)+|\pi_{xy}Q|\ge1/2$ by segment expansion.

Suppose a positive-area layer is adjacent to a different positive-area layer or a nontrivial segment. Choose the receiving layer $A$ and a lattice vertex $v$ of its neighbor outside $A$. When one layer is a segment take it as $A$ and choose $v$ off its line. Otherwise choose a visible edge $pq$ of $A$ with $v$ strictly beyond its supporting line. For a segment take its two endpoints. At fraction $u$ of the receiving band directed toward the neighbor, the section contains $A$ and $(1-u)p+uv$. The extra triangle on base $pq$ has area at least $u/2$ by integrality of its unscaled determinant. This contributes at least $1/4$ to $R$, impossible.

Thus a maximal run of positive-area layers consists of identical polygons. They cannot occupy every layer, for then $R=0$. A boundary of each run meets a singleton. That singleton band receives at least one third the neighboring area by interpolation, hence at least $1/6$. Equality forces that polygon to have area $1/2$. Every other zero-area layer, even a distant one, would also contribute positively by interpolation with any positive-area layer. Thus there is exactly one singleton. Both filled vertical projections have an incomplete row at that singleton, so together they cost at least 1. Every positive layer has a half-unit lattice triangle as its hull and costs at least $1/2$ (it is not a rectangle). The budget $3/2$ permits at most one such layer. A lattice triangle of area $1/2$ has just three lattice points. Therefore $n\le4$, a contradiction.

## 3. Compression and finite check

Two consecutive full layers may be replaced by one. Indeed, split the original solid into the part before the pair, the complete slab, and the part after it. In each outer part the hull is determined by that part and the adjoining full face: a segment coming across that face meets the plane inside the face. The same holds after shortening the slab and translating the upper part down one unit. Both the hull volume and the number of cells decrease by the area of the face. Connectivity and $H$ are preserved. After maximal compression, full layers are isolated, so in general each side has length at most twice the number of incomplete layers plus one.

For the special problem suppose $H\ge3$. Full layers along any one axis must be consecutive. Otherwise a missing cell immediately next to a full layer between two full layers could be inserted without changing the hull. This would preserve connectivity and produce $D'=2/3$ and $H'\ge2$, contradicting $H'\le\lfloor2D'\rfloor^3=1$.

Each side of length at least four therefore contains a consecutive pair of full layers. Shorten such sides until each length is at most three. Each deletion leaves at least one full layer of at least four cells and at least two other nonempty layers, so $n\ge5$ persists. The argument applies anew after each deletion.

For every resulting box choose two positions on each axis, padding smaller supports arbitrarily. Every possible set of holes is contained in the product of these pairs. Enumerate the subsets, rejecting those with fewer than two holes, fewer than five cells, incorrect bounding box or failed connectivity. Two holes are included as a positive control. The [exact checker](checks/kernels.py) finds no example with $6D=10$ and $H\ge3$. It enumerates all supporting planes of triples of noncollinear cube vertices using integer normals, triangulates each face once and sums signed determinants divided by six. Keeping only the endpoints of collinear sets does not change their convex hull.

Since $H\ge D$ and $H$ is integral, $H=2$. Thus $n+2=abc$ with $a,b,c\ge2$; the converse construction removing two opposite corner cells appears in [Kurz](https://arxiv.org/pdf/2612.18485v1#page=65). The four-site staircase shows why the size condition matters.
