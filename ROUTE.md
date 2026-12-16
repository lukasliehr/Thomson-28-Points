# A strategy for the Thomson problem at 28

## New result after the first reduction

The [78-contact theorem](frontier/README.md) closes the whole triangular .90 branch. The link argument covers high-degree cases without map generation. A [two-ring disk proof](disk/README.md) and [two final covers](mixed/README.md) close the graph search, and the [new local test](collar/README.md) proves strict comparison through a squared Gram error of 2.480 under the corresponding chord conditions. Thus a noncongruent minimizer must have **at least one nontriangular contact face**. Additional bounds in [the marked-point update](long/README.md) give cofacial chords below 1.078, a shortest side below .85 in every supporting triangle, and a common-contact interval through 1.16.

The [last six degree cases](high/README.md) complete the hull enumeration. Subsequent [matching](matching/README.md) and [pentagon](fan/ANGULAR.md) inequalities imply $310.440968\le E_{28}$ and reduce a noncongruent competitor to [208 possible triangulations](remaining.txt), with no more than one four and two sevens. At 76 or 77 contacts only eleven triangulations remain, all with degrees five and six. This includes both ways of losing two contacts, namely two quadrilaterals or a single pentagon.

## What would finish the proof

Let $r_{ij}=\|y_i-y_j\|$, $t_{ij}=1-r_{ij}^2/2$, $E(Y)=\sum_{i<j}r_{ij}^{-1}$, and let $r_{(78)}$ denote the 78th shortest of the 378 chords, with multiplicity. Write $X$ for the [exact tetrahedral equilibrium](local/README.md). The current target is
$$
 \text{every global minimizer has } r_{(78)}\le .90.
$$
It is sufficient by the [78-contact theorem](frontier/README.md) and necessary for uniqueness of the global class because $X$ has 78 chords shorter than .814. Equality at .90 is already covered. The smaller [core](core/README.md) and [extension](extend/README.md) suffice if one proves the stronger bound .85 or .857.

## The next reductions to try

1. **One missing diagonal.** [Fourteen marked classes](single/orbits.txt) remain. The worst lower bounds are on regular row 40. Refine the signed turn multiplier on the exceptional edge and use the exact nonedge intervals after deletion. A useful test is to optimize the trial bound on both sides of each possible short-edge cut, keeping the cut with the best weaker child. [This worked on six difficult pairs of deletions](matching/regular.txt). If both children have strict surpluses the parent is excluded. Otherwise retain all unresolved children. Keep an actual hull edge for every supporting-plane test.
2. **Two missing diagonals.** The [two-quadrilateral list](matching/last.txt) has 311 classes after removing the six mixed cases. The [pure pentagon list](fan/ANGULAR.md) has ten. In both, all other contacts are fixed. On the hardest classes, apply the marked local comparison only after establishing its actual pair intervals under a verified relabelling. Even if this comparison fails, the angular bounds can be used as pruning tests in the 53-coordinate fallback of Section 4C.
3. **Three or more missing contacts.** Separate the central triangle of a pentagon when present. For the other deletions keep the pair restrictions and all affine inequalities, as in [the compatibility tests](matching/POSITIONS.md). At a partial matching, re-evaluate the coefficients on the forced edges, delete conflicting partners, and use the sum of the cheapest remaining changes as a bound for every completion. Restricting the remaining edge domains may justify a new shared angular inequality. The two-quadrilateral search demonstrates the benefit of explicitly grouping choices around one forced edge. No runtime guarantee for this extension is known.

Sections 1 and 2 explain the adaptation from 15 and 16. The graph counts in Sections 3 and 4A describe the earlier .85 and .857 route. The new .90 theorem closes that branch. The current counts above supersede the corresponding earlier bounds.

## 1. What succeeded at 15 and 16

The [source list](SOURCES.md) pins both revisions. The counts here refer to the conventional verification packages. The two repositories also have separate formalized calculations with different enumerations.

| Step | 15 points | 16 points |
|---|---|---|
| Product threshold defining a contact | $1/5$ | $3/10$ |
| Strict upper bound on a distinct product at a minimizer | .701 | .717 |
| Gap in products if the pair lacks a common contact, endpoints excluded too | [−.36,.555] | [−.15,.50] |
| Local geometry | 31 links, allow four-cliques and erase both crossing diagonals when drawing the map | Exclude four-cliques by a stationary geometric inequality, then 10 root stars |
| Finite overcover | 250,732 graph keys | 68,205 keys, then 53,790 after counts |
| Removed by the first labelled tests | 250,725 | 53,765 |
| Endgame | Six other graphs and the ordered outer regions of the candidate. The candidate trees have 6,945,117 leaves. | 24 alternatives, 96 outer candidate inequalities and a penalized inner bound |

Three mathematical decisions matter especially here.

**Use minimizers in the global elimination.** The existence theorem rests on compactness and divergence at collision. Take a minimizing configuration, use an explicit trial upper bound and add any multiples of the vanishing tangential forces. For example, with $Y_i,Y_j$ marked, pair the force at $i$ with $Y_j-t_{ij}Y_i$ and vice versa. This gives
$$
 0=\frac{1+t_{ij}}{r_{ij}}+
 \sum_{k\ne i,j}\left[
 \frac{t_{jk}-t_{ij}t_{ik}}{r_{ik}^3}+
 \frac{t_{ik}-t_{ij}t_{jk}}{r_{jk}^3}\right].
$$
A completion of harmonic squares for the unmarked points converts this to an inequality involving only one additional point. A hypothesis of no common neighbor removes part of its domain. This explains how one can certify geometry well beyond an energy-only separation bound.

**Cover combinatorial possibilities first.** Contact rows that are complete give lower and upper intervals on every remaining pair involving those labels. At 15, after removing the crossing diagonals, disk insertion must still allow new hidden spokes across an old diagonal. At 16 a geometric multiplier already forbids that event. A closed patch may be discarded by one inequality valid for every completion. The enumeration may include unrealizable graphs. Symmetries of a graph may permute boxes without imposing equal coordinates.

**Use the labels in the energy bound, then use a different local test.** At degree $l$ the normalized harmonic vectors satisfy $Y_l(x)\cdot Y_l(y)=P_l(x\cdot y)$. Subtraction of the nonnegative square $\sum_a\|\sum_i F_{l,ai}Y_l(x_i)\|^2$ leaves a sum of univariate chord functions. The old graph sweeps used just five degrees. Their cost at hard survivors illustrates why it is worth pricing geometry directly. In the 16-point inner box the simultaneous inequality for $E-.003\sum(t_{ij}-\tau_{ij})^2$ gives a Gram norm below $8.61\cdot10^{-6}$. Orthogonal alignment then reaches the convex chart. This sequence is especially effective because the nearly sharp inequality is needed on just one box.

## 2. Why the 28-point proof is organized differently

The candidate is a tetrahedron and two distinct 12-point orbits, with four free parameters before stationarity. Its Hessian is positive transverse to rotations. A trial configuration alone only gives $E_{28}\le E(X)$. The [local computation](local/README.md) additionally handles all 53 perturbation directions after removing rotations. In particular with $D=\min_{Q\in O(3)}\|YQ-X\|_F$ and $G=\sum_{i<j}(t_{ij}-x_i\cdot x_j)^2$, a stationary separated competitor must satisfy
$$
 D>.38,\qquad G>1.33
$$
**for every labelling** unless congruent. The quartic comparison uses stationarity at both ends. The large radius changes the precision required of the global algorithm. The core only needs $G<1.273$, not a 100-place global inequality.

Choose a triangulation $T$ of all facets of the hull and also form $H$ from chords through .90. These are different objects. A [four-mark exclusion](caps/EXPOSURE.md) shows that every chord through .903 is exposed. It treats two obstructions to a supporting plane together, with the same unit-speed tangent construction at the four points. A quadratic angular test treats free points, and convexity and monotonicity reduce the marked obstruction to a scalar parameter. Thus $H\subseteq T$ without any assumption of generic position. A [packed-lens calculation](caps/README.md) gives a two-contact detour for every edge of $T\setminus H$. Every 3-cycle in $T$ is facial. Since every supporting triangle has a short side, the dual components of removed edges have just one or two edges. This simultaneously limits the polygon sizes and the shapes of the deleted patches.

The [degree and angle proof](incidence/README.md) supplies at most nine deleted edges, at most one pentagon, and $n_4+n_7+3n_8\le9$, where $n_j$ counts degrees in $T$. The [separator proof](separators/README.md) makes the fours independent. At short widths elementary area estimates suffice. The new [marked-vertex charges](wedge/README.md) transport part of the cost of a long rim into the adjacent face and pay explicitly for a rim shared by marks. A single inequality handles every possible position of the marked vertices. This is what makes an unrestricted short-edge theorem affordable.

The [one-four contraction](core/README.md#3-covering-all-the-maps) is particularly helpful. Deleting the four and restoring an appropriate diagonal gives a minimum-degree-five parent unless the two high neighbors are consecutive. In that case flip their shared edge. This makes minimum-degree-five generation sufficient for **every** map with zero or one four, including the broad intervals. The remaining small profiles use disk insertion with an exceptional root. A single 165-entry [triangle table](sieve/README.md) checks millions of outcomes before numerical fitting. On the compact domain, three pair passes and just five final angular witnesses suffice.

## 3. Earlier restrictions on the hard cases

Use $M=M(T)$. The zero-based row IDs from the [437-map catalogue](maps/h6.txt) and those from the [mixed list](pending/left900.txt) are separate. The following implications use the broad energy cutoff $U$ in exclusions and the sharper $E\le E(X)$ in the final comparison.

* With **at most one four** and $M\le.90$, the only possible graphs are catalogue rows 221, 40 and mixed rows 19, 22, 205. Through .885 mixed row 19 is eliminated. Through .87 only catalogue row 221 remains. See the [map](logs/maps.txt), [survey](logs/survey-final.txt) and [angular](logs/angular.txt) logs together.
* With **only degrees five and six** and $M\le.92$, at most five graphs remain. Their 66 shorter candidate edges agree after labelling, and each requires zero, one or two diagonal flips. These length conclusions allow noncontacts in $T$.
* With **at most one four and no added upper limit on $M$**, there is a checked cover by 26,525 records. Relabelling by full adjacency gives [22,759 representatives](pending/distinct.xz), 7,104 without a four and 15,655 with one. Their degree counts satisfy $n_7\le4$, $n_8\le1$, and if $n_8=1$ then $n_7\le1$. This list still includes maps with no geometric realization.
* With **two or more fours** the [additional calculation](extend/README.md) closes the entire range through .857. If there are exactly two fours and at most two sevens, the supplementary calculation also excludes the profile through .87. The general width-1.092 case is open.

The five graphs in the first item have a striking common description. In the numbering of $X$, add the following replacements to the candidate edge set. The [labelling check](sieve/labelling.py) compares the full adjacency after permutation. Every step chooses the other diagonal of two incident triangles. The modified graph alone is asserted, with no claim that its spherical geometry can be reached continuously by those moves.

| List | Row | Removed edges | Added edges |
|---|---:|---|---|
| Regular | 221 | none | none |
| Regular | 40 | (0,9) | (16,24) |
| Mixed | 19 | (0,7), (3,4), (9,12) | (20,24), (23,27), (6,16) |
| Mixed | 22 | (0,7), (2,12), (14,18) | (20,24), (18,22), (11,16) |
| Mixed | 205 | (0,7), (2,5), (12,18) | (20,24), (22,26), (2,16) |

This gives a common labelling for simultaneous displacements and signed-diagonal bounds. It also suggests deliberately allowing several potential diagonals in one comparison. It is not a classification of the wider cases.

### The nearest open comparison on 221

Suppose now that $M\le.87$ and $n_4\le1$. The core forces at least one edge through the exterior side of the .85 cut in any counterexample. There are exactly seven orbits of edges under the action of the reference tetrahedral group. Relative to the candidate, number the orbits by the representatives
$$
 (0,16),\ (16,18),\ (4,27),\ (4,20),\ (4,23),\ (4,11),\ (0,9).
$$
The second orbit has size 6 and all others have size 12. This action preserves the graph and $G$. If any member exceeds a threshold, a single permutation puts a violating member at the representative. Only the representative is constrained in this test. No orbit of the unknown configuration is assumed to have constant lengths.

[peel.py](sieve/peel.py) prices one marked lower window in each of the first five orbits with the objective $E-\mu G_\tau$, using $\mu=.015,.015,.015,.010,.010$, respectively. The [positive margins](logs/peel.txt) after adding $\mu(1.33-10^{-7})$ force those 54 chords below .815. The same calculation first puts orbit six below .825. [shell.py](sieve/shell.py) imposes the 54 upper windows simultaneously, then forces orbit six below .815 with $\mu=.012$. For a grid of 2048 steps from .56 to the imposed upper limit, upper cuts round up and lower cuts round down. A cube meeting a cut only on a boundary point may be omitted there since the neighboring retained closed cube contains it. The [crossing proof](caps/CROSSING.md) justifies the stronger one-common-neighbor interval in these tests.

We can now put one marked edge of the final orbit, say (0,9), above .85. The other 66 edges are all at most .815. The [simultaneous comparison](logs/shell.txt), with $\mu=.015$, gives the following strict bounds on $G$.

| Assumed $M$ | Upper bound on $G$ | Consequence for a noncongruent competitor |
|---|---:|---|
| .857 | 1.305 | Excluded by the 1.33 local comparison |
| .860 | 1.407 | $.38<D<.391$ |
| .870 | 1.801 | $.38<D<.442$ |

The code tests the weaker sufficient cutoff 1.33 on the first row. The displayed stronger number follows from the logged margin with the stated rounding allowance. The displacement limits follow from $G\ge D^4/12$ then $G\ge(28/3-D^2/2)D^2$. The [count witness](maps/README.md) forces at least five chords above .815. All five must belong to this **one orbit of twelve**. There are four triples at the tetrahedral vertices, so at least one such vertex has two long spokes. These are restrictions on real chord lengths. No numerical continuation or assumption of symmetric perturbations enters them.

## 4. How I would finish the proof

The following work is proposed. It is ordered by how cheaply a failed idea can be detected. The numerical results above should remain separate from any later conjectural inference.

### A. Resolve the 12-edge comparison before increasing the map count

After putting a longest edge at (0,9), retain a scalar interval $[a,b]$ for it and impose **the same cap $b$** on the eleven other edges in that orbit. This is the extremal ordering idea from 15. The other 66 chords already have upper cut .815. The count proves that the eleven contain at least four more above .815. For an explicit cover take four of them in all ${11\choose4}=330$ ways. Leave the other seven unrestricted below $b$. All cases overlap harmlessly. For a smaller certificate first price the count on this set, and make the 330-way split only where this fails. Also try grouping by the tetrahedral vertex with two long spokes. Never assume that the endpoint of the longest edge is that vertex.

For a marked case try to show $G\le1.33$, using the existing face proof with an extra penalty on the chosen set. A useful additional constraint has just three variables per triangle. For opposite vertices $k,l$ across edge $i,j$, put
$$
 A=\begin{pmatrix}1&t_{ij}\\t_{ij}&1\end{pmatrix},\quad
 b_v=(t_{iv},t_{jv})^T,\quad h_v=\sqrt{1-b_v^TA^{-1}b_v}.
$$
Because these are actual opposite faces of a radial triangulation,
$$
 t_{kl}=b_k^TA^{-1}b_l-h_kh_l.
$$
Here is a separable way to use the **equality**, which also indicates why both signs of a multiplier are worth searching. Put $a_v=A^{-1/2}b_v$, $u=(a_k,h_k)$, $v=(a_l,-h_l)$. For any reference unit vectors $u_0,v_0$ in this same frame,
$$
 t_{kl}=u_0\cdot v+v_0\cdot u-u_0\cdot v_0+R,\qquad
 |R|\le\frac{\gamma}{2}|u-u_0|^2+\frac{1}{2\gamma}|v-v_0|^2,\quad \gamma>0.
$$
This is the product identity followed by Young's inequality. Each right-hand term involves a **single face**. Multiply the identity by any signed scalar and budget its absolute value against the last two terms. Transfer the resulting linear $t_{kl}$ term to the nonedge price. On the face, use the fixed symmetric and antisymmetric axes of $A$, so all entries are scalar square roots or quotients with positive denominators. If the two face distributions are pretending to put different masses on opposite diagonals, this costs just two face corrections. Subdivision allows refitting the two reference vectors. An ordinary scalar two-point bound has no comparable relation between these five input products and the sixth. The first experiment should target the (0,9) diagonal and the four adjacent hinges.

If the best Gram bound stays above 1.33, use the [three-direction calculation](local/MODES.md) on the much smaller remaining interval. Write $d=Vw+z$, with $V^Tz=0$ and $Z=z^TH_{24}z$. The exact restrictions include
$$
 .1565\,|w|\le .0458+.395\sqrt Z,\qquad Z>.0011.
$$
The proposed split is in three coordinates of $w$, leaving all the other directions in a single quartic comparison. Refit the scalar inequalities from the local proof on $D\le.442$. In this range $\sqrt2 D/.648226<.965$, so the current scalar parametrization stays below its singularity. For a chord with upper bound $b$, the polynomial
$$
 b^2-r_{ij}(X)^2-2(x_i-x_j)\cdot(d_i-d_j)-|d_i-d_j|^2
$$
is nonnegative. Subtract this times any positive semidefinite quadratic form in $d$ before the quartic matrix test. The inequality for a lower chord bound has the other sign. Do the same with the intervals of $w$ and the two displacement radii. All products still have degree at most four. The success criterion is a positive matrix after exact cancellation of allowed identities. No such certificate over the whole remaining interval is asserted here.

### B. Generate the missing maps with pressure bounds inside the recursion

The [original hull list](residual/hulls.xz) is now known to cover the full problem. The [six high-degree cases](high/README.md) were excluded, in part by starting a disk at a four. The following describes the partial-map argument for possible faster replays. Keep the cumulative degree and face restrictions of [the incidence proof](incidence/README.md). If sevens are scarce, root at one of the rarest degrees instead, as in [the two-four recursion](extend/two.cpp). Do not require a fixed root to have more symmetry than is proved. In each open hole, retain all possible boundary identifications permitted by the disk rule. The mod-two boundary count above gives a local test on any connected set with known rows. If its selected-face boundary has at most five edges and both disks would be overpopulated, reject before completing the map.

A simple way to price **every completion of a partial map** using the current 165-entry table is the following. Label selected closed vertices arbitrarily and all other vertices, including future ones, by a common default. Each completed face contributes its least table entry over all still possible opposite labels. For each missing face use the least entry over all corner and opposite states consistent with what is proved. In particular a missing face cannot have a closed corner. The number of faces is 52, and the vertex sum is already known. The resulting integer bound applies to every completion. If few rows are closed this is weak. Improve it by tracking the number of occurrences of each color as an opposite. A vertex of final degree $d$ occurs exactly $d$ times as a corner and $d$ times as an opposite. Add any linear prices times these count identities, taking the minimum allowed degree when needed. These are additive integer inequalities reusable across millions of branches. A bound that depends on a chosen extension cannot prune its parent.

On complete maps, avoid trying every subset of long edges. The dual components are isolated or one- or two-edge paths, with at most one two-edge path. Use one binary variable per edge indicating chord above .90 and one table per incident face giving the interval lower bound for each of its allowed bit triples. Carry counts of removed edges and faces with two removals. Eliminate a bit by adding all its incident tables and minimizing over that bit. Retain all other incident bits as indices. For the proof, disjoint groups of original factors have disjoint internal variables after conditioning on their common frontier. This gives exact minimization by induction. Even ignoring the path restrictions gives a valid relaxation. Add the restrictions once a bottleneck is observed. A fixed integer price table should handle most graphs before fitting individual matrices.

### C. Resolve the near-flips and keep a complete fallback

Start on the five graphs in Section 3, using the common labels and the signed identities across the changed diagonals. The map table depends on the actual triangulation. A flip in a labelling certificate **does not** entitle the verifier to apply a supporting-plane test after changing the diagonal. At a coplanar tie either triangulation can be chosen. To avoid a branch at a nearly flat hinge, cover the two choices by their shared boundary in a convex contact face and retain both length ranges. Use local penalties to either rule out a branch or force a labelling into the stationary comparison.

If that is not enough, consecutive products of short edges form valid split coordinates. With a fixed oriented face one can reconstruct each next point by the two projections and the signed square root in the formula above. The sign across each actual common edge is fixed. Traverse a dual spanning tree, checking all repeated locations and the other edges for consistency. Subdivide only edges needed to place new points. There are three initial products and two more per new vertex, at most $3+2(28-3)=53$ real variables. A nondegenerate support face is a valid anchor because its plane offset is positive and its vertices are distinct points on a circle. Branching on later, redundant products is allowed for efficiency if both children are covered. Use the exact stationarity equations
$$
 \sum_{k\ne i}(t_{jk}-t_{ij}t_{ik})/r_{ik}^{3}=0
$$
and, only at a minimizer, the second variation for any tangent vectors $v_i$:
$$
 \sum_{i<j}\left[
  \frac{3((y_i-y_j)\cdot(v_i-v_j))^2}{r_{ij}^5}
  -\frac{|v_i-v_j|^2}{r_{ij}^3}
  +\frac{|v_i|^2+|v_j|^2}{2r_{ij}}
 \right]\ge0.
$$
A proposed negative direction can be projected to local tangent planes and checked on a whole interval box. An inaccurate direction only loses the exclusion.

There is a useful completeness guarantee independent of the success of the fitted bounds. Suppose the candidate really is the unique global class. Configurations with separation at least .562 and $r_{(78)}\ge .85$ form a compact set disjoint from that class. The energy has a strictly positive gap on this set. The order-statistic condition can be checked by requiring **at least 301** pair lengths at least .85. Even crude converging interval evaluation and refining the candidate energy would eventually work. For a topology-free version, fix one point at the pole, put a second non-antipodal point on the zero meridian and cover the remaining sphere charts by compact patches. One can choose an adjacent pair in $T$ for that second point, so there is no antipodal degeneracy. Subdivide fairly, retain only boxes that can still satisfy the closed conditions, and reject on a strict energy lower bound. If arbitrarily fine unrejected boxes existed, a converging subsequence would limit to a counterexample. This proves conditional termination. It provides no useful bound on the number of boxes. The point of the map and harmonic reductions is to reserve such refinement for very few cases.

## 5. Measures for the next run

Report the remaining parents, distinct marked patterns and certified lower margins at every stage. For a shared energy inequality, record how many assignments it covers and how many intervals need a closer examination. A count of degree profiles alone gives little information about the verification cost. The [isolated core replay](logs/isolated.txt) gives a reference size and time. Only after every remaining graph and every interval in its cover have been checked would the argument establish a global solution.
