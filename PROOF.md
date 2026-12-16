# Twenty-eight Coulomb charges on the sphere

## Statement

Let $E(Y)=\sum_{i<j}|y_i-y_j|^{-1}$ for $Y=(y_0,\ldots,y_{27})\in(S^2)^{28}$. Set $E=+\infty$ at collisions.

**Theorem.** The configuration $X$ defined in Section 1 is the unique minimizer of $E$ up to permutations and the action of $O(3)$. In fact a stationary $Y$ with $E(Y)\le E(X)$ is congruent to $X$.

This is a computer-assisted argument. The linked lemmas and their finite checks are part of the proof. The presentation below uses the [compact route](shallow/README.md), for which the command is `python -B verify.py compact --jobs 12`. The [verification guide](REPLAY.md) also gives the longer route with separate enumerations for the two highest contact counts. The [complete inventory](SHA256SUMS) pins the inputs and programs.

## 1. The comparison configuration

Use the group of cyclic coordinate permutations and diagonal sign changes of product one. Take the orbits of the unit vectors proportional to
$$
 (1,1,1),\qquad (a,b,1),\qquad (c,1,d).
$$
The first orbit is a regular tetrahedron. The next two each contain twelve points. To specify $a,b,c,d$, take the unique zero in the box of sup radius $10^{-132}$ about [PARAM](local/candidate.py). The four equations are the two tangential components of the force at each of the last two orbit representatives. For example, the tangent directions at the middle representative can be taken to be $(1,0,-a),(0,1,-b)$. Cyclic symmetry gives zero tangential force on the tetrahedron. Equivariance gives stationarity on the other orbits.

Here and below decimals in inequalities denote exact rationals. For the four-equation map $F$, centre $m$ and $B=F'(m)^{-1}$, the [contraction test](local/README.md#equilibrium-and-geometry) verifies $\|BF(m)\|_\infty<10^{-132}/4$ and $\|I-BF'(u)\|_\infty<1/4$ on the box. Thus $u\mapsto u-BF(u)$ is a contraction of the box into itself. The same interval evaluation gives
$$
 E(X)=310.49154235820184904127\ldots < U=310.491543.
$$
It proves that 78 chords are shorter than $.813762$ and all others exceed $1.062153$. The 52 triangular cycles of the short-edge graph are strictly supporting triangles. This defines the reference graph $T_X$.

A finite minimum exists by compactness, since a sequence approaching a collision has unbounded energy. A minimizer therefore satisfies the sphere stationarity equations. Assume for a contradiction that a stationary configuration $Y$ of energy at most $E(X)$ is not congruent to $X$.

## 2. Geometric restrictions independent of the graph

For $r_{ij}=|y_i-y_j|$ write $t_{ij}=1-r_{ij}^2/2$. Let $P_l$ be the Legendre polynomial with $P_l(1)=1$ and choose real spherical harmonics with feature map $Z_l$ satisfying $Z_l(x)\cdot Z_l(y)=P_l(x\cdot y)$. For $H=\sum p_lP_l$, $p_l\ge0$ at positive degrees, with $H(t)\le(2-2t)^{-1/2}$, the energy of any $m$ free points is at least
$$
 \frac m2(mp_0-H(1))+\frac12\sum_{l>0}p_l\Big\|\sum_{y\ \mathrm{free}}Z_l(y)\Big\|^2.
$$
This follows by expanding the squares. Mark the other points. For tangent vectors $V_i$ supported at the marks we can add the zero first variation
$$
 \sum_{i<j}\frac{V_i\cdot y_j+V_j\cdot y_i}{r_{ij}^3}=0.
$$
Completing squares with shifts $Q_l$ costs $\|Q_l\|^2/(2p_l)$ for each $p_l>0$ and permits a linear term in the free harmonics. The [marked-point inequality](caps/README.md#one-energy-inequality-for-all-the-tests) specifies the sign convention and all scalar tests. Choices of velocities and shifts adapted to a proposed geometric obstruction give the following bounds.

| Consequence | Lemma and certificate |
|---|---|
| Separation $>.562$ and support function $>.838$ in every direction | [Pair and cap tests](caps/README.md) |
| Every chord through $.903$ is a strictly exposed edge | [Four marked points](caps/EXPOSURE.md) |
| Cofacial chords are shorter than $1.078$, with at least one side below $.85$ in every supporting triangle | [Plane and triangle tests](long/README.md) |
| Two points at distance in $[.876,1.16]$ have a common neighbour at both distances below $.90$ | [Lens test](long/README.md) |
| If arcs with chords at most $.97$ and $.90$ cross, all four sides have length below $.90$ | [Crossing test](caps/CROSSING.md) |

Here a supporting triangle means three points in a common supporting plane. Arbitrary tangent velocities can be used because $Y$ is stationary. All angular choices used to obtain interval bounds are quantified in the cited tests. In particular these bounds precede any assumption on a graph or on symmetry.

## 3. The two graphs

Every point is a vertex of the convex hull, and the origin is strictly interior. Triangulate every facet by any noncrossing diagonals, without new vertices. Write $T$ for the resulting spherical triangulation under radial projection. It has 78 edges and 52 triangles. Let $H$ now denote the graph of chords at most $.90$. We have $H\subseteq T$ by exposure.

By [faciality](incidence/VALENCE.md) all triangular cycles in $T$ are faces. Each of the $L=78-|E(H)|$ long edges has a common contact neighbour, so one of its two incident triangles has no other long edge. No triangle has three long sides. In the dual graph the long edges consequently form disjoint single edges and two-edge paths. Erasing them creates quadrilaterals and pentagons. A repeated outer vertex of a three-triangle fan would give a four-clique all of whose triangles are facial, impossible on 28 vertices. The [semicircle test and projection argument](incidence/GEOMETRY.md) give convex contact faces. Hence
$$
 L=q+2p
$$
for $q$ quadrilaterals and $p$ pentagons. The [incidence inequalities](incidence/README.md) give $L\le9$, $p\le1$, and degrees four through eight in $T$.

A pair outside $T$ has chord greater than $.903$. With no common contact its chord exceeds $1.16$. When $p=0$, a pair outside $T$ with only one common contact has chord greater than $.97$. Indeed a shorter or equal chord cannot cross a contact by the crossing test. Nor can its interior arc contain another vertex by separation. The pair must then lie in a contact face, but the ends of a quadrilateral diagonal have two common contacts. With a pentagon present, the [fan argument](fan2/README.md) allows a different bound for a pair inside that face.

## 4. One inequality on a triangulation

For every $l\ge1$ choose a real factor matrix $F_l$ with 28 columns. Only finitely many are used. Put $A_l=F_l^\top F_l$. Positivity of the Legendre kernels gives
$$
 E(Y)\ge-\sum_l\operatorname{tr}A_l
           +\sum_{i<j}\psi_{ij}(r_{ij}),\qquad
 \psi_{ij}(r)=\frac1r-2\sum_l (A_l)_{ij}P_l(1-r^2/2).
$$
A nonedge contributes the minimum over a permitted interval. For example, if there are $k>0$ common contacts, put $a=1-.90^2/2$ and $b=1-.562^2/2$. The scalar product of the sum of the endpoints with the sum of those neighbours is at least $2ka$. Cauchy–Schwarz gives
$$
 t_{ij}\ge \frac{2ka^2}{1+(k-1)b}-1 .
$$

Split an edge term equally between the two incident triangles. A vertex weight $h_i$ permits subtracting $h_i\alpha_{fi}$ in every incident face $f$ and adding $2\pi h_i$ to the constant. Here $\alpha_{fi}$ is the angle in the spherical triangle. Each edge permits adding a transfer $B_e(r_e)$ on one side and subtracting it on the other.

One more freedom is important. For a common edge of chord $r$ in a triangle with remaining chords $x,y$, put $C=(x^2+y^2-r^2)/(2xy)$. This is a Euclidean cosine. The two incident values sum to a nonnegative number by [the supporting-plane argument](incidence/BOXES.md#the-signed-turn-at-a-hull-edge). Thus one can subtract $w_e(r)C$ on **both** sides for any nonnegative common weight. This argument needs the actual supporting triangulation, and permits flat ties.

On each face take a lower bound over the three side intervals after all these changes. Their sum with the adjusted constant and nonedge prices is still a lower bound. Restricting factors, multipliers and transfers to depend on a few vertex colours instead gives the [shared face tables](sieve/README.md). Every assignment of the colours is valid. The search for a good assignment can be heuristic because each accepted sum is evaluated again with integers.

## 5. Why the hull list is exhaustive

Write $f=n_4$ and $b=n_7$ for counts in $T$. The [short-cycle tests](separators/README.md) imply that a separating four-cycle has a singleton side and that a five-cycle has at most three vertices on one side. A [perimeter proof](separators/PERIMETER.md) justifies the polygon bound used in the latter test. The [boundary count](core/README.md#2-a-boundary-argument-at-a-vertex-of-degree-four) makes the fours independent and gives each at least two neighbours of degree at least six. The [full-width profile bounds](profiles87/README.md) give $f\le5$. The [degree-eight proof](valence/README.md) uses the wide parent catalogue below for $f\le1$ and a separate forced second ring for larger $f$.

* At $f=0$ the parent is a minimum-degree-five triangulation on 28 vertices. At $f=1$, if opposite neighbours of the four have degree at least six, delete the four and insert the diagonal joining the other two. The resulting 27-vertex parent has minimum degree five. Otherwise the two high neighbours are consecutive. Flip their common edge to the edge joining the four to the opposite vertex on its far side. This new edge did not exist by faciality of every triangle. The 28-vertex parent again has minimum degree five. The [inverse tests](core/README.md#3-covering-all-the-maps) on the two parent lists cover these alternatives. The wide tables leave 22,759 distinct words, of which 94 contain an eight.
* After eliminating eights, for $2\le f\le5$ and $0\le b\le3$, use [the two-ring construction](disk/README.md) on the full intervals. A four has an induced link cycle. Exterior links at its neighbours join to a simple second ring, since repetition at nonconsecutive rim neighbours would give an adjacent four by the four-cycle test. The rest is a disk. At a boundary edge of an active hole, the third vertex of the filling triangle is new or is already on that boundary. These two operations and the degree and faciality checks give a complete recursion. [Full-interval repricing](residual/README.md#1-the-full-chord-interval) together with the preceding family gives 4,702 hulls.
* The [wide link test](profiles87/LINK.md) leaves exactly six pairs at $f\ge2,b\ge4$. Each precludes a pentagon. Two are excluded by direct sector inequalities and four by further disk enumerations in [the high-degree proof](high/README.md). This uses the link table before discarding any low contact-deficit counts.

To prove the two parent lists complete, distinguish an ordered face. Its removal gives a triangulated disk with numbered triangular boundary. At a boundary edge the third vertex of the next triangle is either on the boundary, splitting into two disks, or in the interior, exposing a new boundary vertex. In the latter case subtract the disks already containing the removed edge as a chord. Such a chord cuts off a triangular disk with a nonempty interior by minimum degree five at the exposed vertex. This observation removes the endpoint demands in the subtraction. The [disk recurrence](parents/README.md) counts exactly 97,968,165 and 373,267,186 rooted maps on 27 and 28 vertices. The same checker verifies the generated rotation systems, sorts complete canonical codes and counts their rooted versions by orbit size. The totals agree exactly.

Further labelling tests leave 3,695 hulls. This enumeration is used with **all** $L$ in the compact proof. All explicit lists are covers. A repeated representation can waste work, but equality of full adjacency after relabelling is needed to transfer a graph-specific exclusion.

## 6. Excluding the nontriangular contact cases

If $p=1$, there is one central triangle and two ears in the triangular lift of the pentagon. The [fan inequalities](fan/README.md) leave 1,030 positions, with at most five accompanying quadrilaterals. Rooted face isomorphisms reduce this to 838 tests. In [the final fan bound](fan2/README.md) the cost of a nonedge can change when a contact is deleted. A linear price for each broken incidence of a two-edge path is transferred to the optional deletion responsible. All 838 representatives are excluded simultaneously for every accompanying count.

Suppose $p=0$. The deletions form a matching in the dual map. For one set of coefficients let $c_f$ be a lower price on the all-short triangle $f$ and $c_{f,e}$ a lower price when its edge $e$ is marked. The face sum for a matching $M$ is bounded below by
$$
 \sum_f c_f + \sum_{e=fg\in M}
    (c_{f,e}-c_f+c_{g,e}-c_g).
$$
Every negative occurrence cancels the very same price in the first sum. The two sides of each transfer still cancel. The [matching calculation](matching/README.md) handles changing nonedge intervals by additional affine charges. This gives bounds of the form $C+\sum_{e\in M}d_e$.

For a matching of prescribed size $L$ one can sum the $L$ cheapest changes, ignoring compatibility. For any nonpositive face weights $u_f$, another lower bound is
$$
 C+\sum_f u_f+ s_L\big((d_e-u_f-u_g)_{e=fg}\big),
$$
where $s_L$ sums the $L$ smallest arguments. This holds because all the matched endpoints are distinct. These formulas apply also at $L=0,1$.

For $L\ge2$ the [compatibility calculation](matching/POSITIONS.md) combines the affine charges with vertex inequalities. It eliminates a pair of deletions if it admits too few common partners, or if any lower estimate with the two deletions compulsory already exceeds $U$. A valid matching survives each deletion of an incompatible pair. At $L=2$ this leaves 126,583 placements with specified contact graphs. Repricing, group tests and relabelling reduce these to [21 representatives](near/README.md). For $L\ge3$ the [first simultaneous bounds](many/README.md) exclude 846 of 881 hull/count pairs. To refine the remainder, order the possible deletions. Every nonempty set has one first member. Force this member and exclude all predecessors. Repeat on the still eligible set, forcing every remaining option when their number equals the number needed. The [ordered calculation](grouped/README.md) includes an orbit version for $T_X$ and leaves 38 full markings. These and the preceding 21 give 59 cases. At this point no assignment with $L\ge5$ remains.

## 7. The two low counts

The [joint low-count proof](shallow/README.md) excludes $L=0$ and $L=1$ on 3,586 of the 3,695 hulls. On each other hull there are just 79 positions, including the empty matching. With the common harmonic factors, each nonedge is priced for four possible common-contact counts. For each of the 79 positions choose its own count by squaring the corresponding adjacency matrix. The 176 fixed witnesses exclude 8,514 positions directly. The remaining 97 positions have the following separate checks.

* Seventeen single marks are covered by [13 fixed rooted classes](near/one.txt) and the [last single-mark cover](narrow/README.md).
* All 78 possible single marks on $T_X$ are reduced by graph automorphisms to seven orbits. [The marked calculation](mixed/one/README.md) excludes six, and confines the last one to length below one and a squared Gram discrepancy below $2.300$ in suitable labels.
* The empty matchings are regular rows 40 and 221. [A binary cover](mixed/README.md#excluding-regular-row-40) excludes row 40. On row 221, the reference hull, [the angular Gram test](mixed/check221.py) proves a labelling with discrepancy below $2.468$.

For completeness, write $G=\sum_{i<j}(t_{ij}-x_i\cdot x_j)^2$. Angular tests for $E-\mu G$ use the same machinery, since a square of an inner product uses only degrees zero and two. The remaining linear term uses degree one. The verifier bounds the reference-product errors explicitly. A lower bound $M$ on $E-U-\mu G$ gives $G\le -M/\mu$ for a competitor when $\mu>0$.

For these last two comparisons the [stationary local inequality](collar/README.md) is essential. After aligning by a best orthogonal transformation, let $d=Y-X$ and $D=\|d\|_F$. The identity $X^\top X=(28/3)I$ follows from the sign changes and cyclic permutations. Expanding the Gram difference at the best alignment gives $G\ge D^4/12$ and $G\ge(28/3-D^2/2)D^2$. The second bound is used on its increasing branch, justified by the first. The ordinary and marked comparisons respectively apply through $G=2.480$ and $G=2.300$, on their verified chord domains.

To see the nature of the local test, for a reference difference $v$ and its displacement $e$ set $r=|v|$, $s=|v+e|/r$, $t=|e|/r$, $z=v\cdot e/r^2$ and $p=|d_i|^2+|d_j|^2$. The [two endpoint equations](local/README.md#using-the-equilibrium-equations-at-both-endpoints) give the identity
$$
 E(Y)-E(X)=\sum_{i<j}\frac1r\left[
 \frac1s-1+(1-\eta)z+\frac{\eta(z+t^2)}{s^3}
 +\frac p4\left(1-\eta-\frac\eta s\right)\right].
$$
The [scalar checker](collar/bound.py) bounds these terms by polynomials of degrees two through four in the displacement. Sphere identities, alignment and the permitted chord intervals supply matrix corrections. Strict positivity of the resulting quadratic form on the 84 linear and 3,570 quadratic monomials is verified by an [integer residual test](collar/positive.cpp). Hence $0<D$ in the stated domains would give $E(Y)>E(X)$. At $D=0$ the configurations agree up to congruence, which cannot occur with a missing contact. This deals with both low counts.

## 8. The final angular inequalities

The [ordinary and spline cover](shallow/README.md#a-smaller-last-cover) treats the 59 full markings. For 56 markings it verifies ordinary binary trees. In the other three the actual graph $T$ is the candidate graph and the missing pairs are, in suitable reference labels,
$$
 \{(0,7),(1,15)\},\qquad
 \{(0,7),(3,4)\},\qquad
 \{(0,7),(1,15),(2,11)\}.
$$
Cut each remaining member of the twelve-edge orbit at $.815$. There are $1024+1024+512$ assignments. Each ordinary certificate can cover a prefix, including all choices of unconstrained bits. A certificate can be transported by a verified graph automorphism preserving the marked set. The bit-mask union checker requires every assignment to be covered by an ordinary certificate or by one of the 165 spline certificates. The bits concern labels throughout, with no hypothesis of geometric symmetry.

On each edge supplement the signed transfer in Section 4 by a piecewise affine function. On marked edges use a nonnegative piecewise affine weight on the opposite cosine. Both functions have nine equally spaced knots on the corresponding full interval. This is the [terminal computation](closure/README.md). All accepted interpolation boxes are contained in single knot segments. The signed transfer adds zero pure curvature. For a marked edge $r$ the additional pure second derivative of $-w(r)C$ in $r$ is $(w(r)+2rw'(r))/(xy)$. In the other two coordinates it is bounded in absolute value by $1.078^2/(4\cdot .56^4)$. On a box of widths $b_i$ with upper bounds $K_i$ on pure second derivatives, the least corner lower bound minus $\sum_i K_i b_i^2/8$ is a lower bound throughout, by repeated linear interpolation. Thus the finite grids do not restrict the competing configurations to a discrete set.

All 2,254 ordinary tests of the compact cover are strictly positive. For the three lists, containing 127, 25 and 13 spline tests, the respective least verified lower bounds on $10^9(E-U)$ are 8,566, 7,413 and 29,529. Every remaining assignment therefore gives $E(Y)>U$. This is the required contradiction.

Since $X$ is an admissible configuration and every global minimizer must be congruent to $X$, the minimum is exactly $E(X)$ and equality characterizes its orthogonal and permutation orbit. The argument uses the enumerations, sign checks and trust assumptions in the [verification guide](REPLAY.md).
