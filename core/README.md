# A short-edge theorem without a degree hypothesis

Let \(X\) be the exact tetrahedral equilibrium in [the local proof](../local/README.md). Work with the unordered Coulomb energy, and put \(U=310.491543\). For a configuration with the origin inside the hull, let \(T\) be any triangulation of its boundary using the given vertices. Include inserted diagonals in all edge tests. Define
\[
M(T)=\max_{ij\in T}\|y_i-y_j\|.
\]

**Theorem.** Suppose \(Y\) is stationary, \(E(Y)\le E(X)\), and some \(T\) has \(M(T)\le 17/20\). Then \(Y\) is a relabelled orthogonal image of \(X\). The proof does not prescribe any vertex degrees or symmetries.

**Exact remaining question.** A global minimizer exists by compactness, with infinite cost at collisions. Every minimizer is stationary. Thus global optimality and uniqueness of \(X\) are equivalent to this assertion about global minimizers alone:
\[
\#\{i<j:\|y_i-y_j\|\le 17/20\}\ \ge\ 78.
\]
Indeed, every one of these pairs is exposed, and every triangulation has exactly 78 edges. Conversely the candidate has 78 chords shorter than 0.814. A noncongruent minimizer must have **at most 77** chords through 0.85. It has a longer edge in every triangulation, potentially an inserted diagonal. This last assertion is a reduction. The bound of 78 from below is open.

## Inputs

Use the [two-mark proofs](../caps/README.md), the [four-mark exposure lemma](../caps/EXPOSURE.md) and the [stationary comparison](../local/README.md). They give the following for the case under test.

* All chords exceed 0.562. The support function exceeds 0.826, so every facet has positive offset.
* Every chord through 0.903 is an exposed edge. In particular every nonedge of \(T\) exceeds 0.903. In the short case \(T\) cannot have a diagonal inside a flat facet.
* Every pair at chord in \([0.876,1.140]\) has a common neighbor through 0.90. A nonedge with no common neighbor in \(T\) has chord above 1.14.
* In any labelling the inequality \(G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2\le1.33\) suffices for congruence, since \(E(Y)\le E(X)\).

The stronger height 0.838, the incidence count calculation, the general separator inequalities and the full 437-map calculation are unnecessary for this theorem. Run `python -B verify.py core --jobs 3` from the package root.

## 1. Small cycles by area alone

Project \(T\) radially. Its triangular faces form a geodesic triangulation of the sphere. Euler gives 52 triangles, 78 edges and total degree 156. The short case also implies Euclidean circumradius \(<.546\) on every triangle, as used in the table verifier. The largest Euclidean angle is at least 60° and less than 120°. Indeed, for sides \(x,y,z\in[.562,.85]\),
\(x^2+y^2+xy\ge3(.562)^2>(.85)^2\). Apply the sine law to get radius at most \(.85/\sqrt3\).

Put \(a=1-.85^2/2\), \(b=1-.562^2/2\). Any convex combination of three vertices with products at least \(a\) has norm at least \(\sqrt{(1+2a)/3}>b\). The normalized combination therefore has product above \(b\) with at least one of the three vertices. Thus a three-cycle has no extra vertex on its small side and bounds a face. In particular every edge has exactly two common neighbors and every link is an induced cycle.

The spherical angle opposite product \(x\), with the other products \(y,z\), has cosine \((x-yz)/\sqrt{(1-y^2)(1-z^2)}\). It increases in \(x\), and its derivative in \(y\) has the sign of \(xy-z\). Thus a maximum occurs at corners of the product box, and the same holds after interchanging \(y,z\). A lower bound is \((a-b^2)/(1-b^2)\) when the numerator is negative. [area.py](area.py) places every angle strictly between \(2\pi/9\) and \(2\pi/3\). Hence all degrees are 4 through 8.

For products \(x,y,z\), write \(D^2=1+2xyz-x^2-y^2-z^2\), \(W=1+x+y+z\). The spherical area of the small triangle is \(2\arctan(D/W)\), by the solid angle formula. A lower bound \(s\) is equivalent to positivity of \(D^2-\tan^2(s/2)W^2\), which is separately concave. The eight corners suffice. This gives
\[
 S>0.14645,\qquad S>0.1694\quad\text{if at least one side is at least }0.78.
\]

A simple cycle of \(k=4\) or 5 edges has perimeter less than \(2\pi\). Its smaller spherical area with every chord at most \(r\) is at most
\[
 B_k(r)=2k\arcsin\!\left(\frac{\cos(\pi/k)}{\sqrt{1-r^2/4}}\right)-(k-2)\pi.
\]
A [direct proof](../separators/PERIMETER.md) is available. The bound also follows from the [polygonal isoperimetric inequality of Datta and Gupta](https://arxiv.org/abs/2409.06529) and the right triangle obtained by bisecting a central sector of the regular polygon. For a nonconvex boundary, take two points halfway around the perimeter from each other. Every point on the curve has sum of distances to them less than \(\pi\), hence positive product with their sum. Central projection in this hemisphere gives a simple plane polygon. Its spherical convex hull has at most \(k\) corners, contains the smaller disk, and has no larger perimeter, by the triangle inequality along the boundary arcs between consecutive extreme vertices. Allow redundant collinear vertices by a limit and use monotonicity of the displayed formula.

A triangulated disk with \(j\) interior vertices and boundary length \(k\) has \(2j+k-2\) triangles. If \(j\ge2\) at \(k=4\), or \(j\ge4\) at \(k=5\), this is at least 6 or 11, respectively. If every boundary edge is shorter than 0.78, use \(B_k(.78)\). Otherwise the longest boundary edge meets at least one triangle of area above 0.1694 on each side.

| Cycle length | All edges below .78, area ceiling | Required area | Otherwise, area ceiling | Required area |
|---|---:|---:|---:|---:|
| 4 | .72145 | .87870 | .88908 | .90165 |
| 5 | 1.30421 | 1.61095 | 1.63161 | 1.63390 |

Consequently a 4-cycle has at most one vertex on one side. A 5-cycle has at most three. This works even for cycles with chords. The narrow margin in the last column is why it is useful to price one boundary triangle separately.

## 2. A boundary argument at a vertex of degree four

Here and below “a four” means a degree-four vertex of \(T\). For a set \(S\) of vertices select all triangles meeting \(S\). Let \(f_j\) count triangles with exactly \(j\) vertices in \(S\), and let \(e\) count edges within \(S\). Then
\[
 f_2=2e-3f_3,\qquad f_1=\sum_{i\in S}d_i-4e+3f_3.
\]
Every boundary edge of this union is opposite a single selected vertex in a triangle of type 1. The mod-two boundary is an even simple subgraph with at most \(f_1\) edges. When the selection is nonempty and proper the boundary is nonempty by dual connectivity. If \(f_1\le5\) it has to be a single simple cycle, since two edge-disjoint cycles need at least six edges. The selected triangles fill exactly one disk by connectivity on each side. All vertices in \(S\) are interior.

* Two adjacent fours give \((f_1,f_2,f_3)=(4,2,0)\). The boundary has length at most four, with six selected and 46 other triangles. Neither a facial triangle nor the four-cycle bound permits this. Thus the fours are independent.
* If three consecutive neighbors of a four all have degree five, take these three and the four for \(S\). The link is induced and \(e=5,f_3=2\). This gives \((5,4,2)\), so there are 11 selected and 41 other triangles. Again no cycle of length at most five is possible. Thus **each four has at least two neighbors of degree at least six**.

The [marked-vertex inequalities](../wedge/README.md) now give \(n_4\le2\). If \(n_4=2\) they give \(n_7+2n_8\le1\). We use both restrictions before generating any graphs.

## 3. Covering all the maps

With no four, generate the simple sphere triangulations of minimum degree five on 28 vertices. With one four, a useful shortcut uses **the same generator twice**, on 27 and 28 vertices. These operations are on maps alone. There is no assumption that the parent is itself a hull of a favorable configuration.

Let \(v\) be the four.

1. If two opposite neighbors have degree at least six, delete \(v\) and join the other two by a diagonal. The link was induced, so the resulting triangulation is simple. The first pair loses one degree each, the other pair keeps its degrees. When all four neighbors have degree at least six, retain the larger degree sum on the diagonal, allowing ties. The result has minimum degree five on 27 vertices.
2. Otherwise exactly two consecutive neighbors have degree at least six. Call them \(a,b\), and let \(j\) be the vertex across \(ab\) from \(v\). Replace \(ab\) by \(vj\). The new edge cannot already exist. Such an edge would make a four-clique all of whose triangles would have to be facial, exhausting the sphere. Now \(v\) has degree five and \(j\) has gained one. The two other neighbors of \(v\) have degree five. The parent has minimum degree five on 28 vertices.

[family.cpp](../sieve/family.cpp) reverses both operations in the cyclic words. For the first operation test every undirected edge with nonadjacent opposites. In the second test every directed edge from a five to a vertex of degree at least six with the two required fives in the link. The only possible parent degree nine is the far endpoint in the second operation. All added degrees in the child must be at most eight. Extra triangles are rejected only when a required edge fails the two-common-neighbor condition. Parent generation uses [plantri 5.8](https://users.cecs.anu.edu.au/~bdm/plantri/) with `-m5a` in both sizes. An [independent disk recurrence](../parents/README.md) verifies that both lists are complete. We include the unmodified [generator source](../sieve/vendor/plantri.c), [notice](../sieve/vendor/NOTICE.txt) and [license](../sieve/vendor/LICENSE-2.0.txt).

With two fours, write \(s=n_7\in\{0,1\}\). The degrees are counted by \((n_4,n_5,n_6,n_7)=(2,8+s,18-2s,s)\). [two.cpp](two.cpp) starts with the link of one four if \(s=0\), and of the unique seven otherwise. All other degrees are at most six. There is one complementary disk. Select a step \(ab\) on the last open disk. The triangle filling this step within the disk has third vertex either new or another boundary vertex \(c\). In the first case replace \(ab\) by \(ac,cb\) on the boundary. In the second case each longer boundary arc from \(c\) to the step ends gives a new disk after adding a chord. A three-sided subdisk is filled, since all triangular cycles are facial and there are already vertices outside. A previously drawn edge cannot be inserted as a new diagonal inside the hole. Simple boundaries are preserved. Different holes can share vertices, and a vertex is closed only when absent from every open boundary.

This recursion tries all these choices. It rejects a seventh neighbor of a nonroot, an edge with too many common neighbors, two adjacent closed fours, a closed degree below four or too many determined degrees of a type. A vertex at six has its final degree. A saturated boundary endpoint forces the third vertex to be the existing boundary neighbor at that end. Counts check the target after all vertices have been inserted. Thus an actual extension always has a retained branch. Each step fills a triangle. The array of 40 disks suffices since each surviving disk needs at least two of the 52 triangles, and a checked bound guards insertion.

## 4. The energy computation

There is one [table of 165 prices](../sieve/short850.json) for all these maps. Its [proof](../sieve/README.md) uses three vertex labels, arbitrary even on adjacent vertices. For each of the 52 triangles it sees the three corner labels and the three opposite labels in the neighboring triangles. A change of labels is an independent choice of test function. It never asserts equality of vertices of the same label.

The [recorded run](../logs/core.txt) has these counts. They include repeated representations in the last four rows, so they are not counts of nonisomorphic maps.

| Source | Number tested before the stated rejections | Left after the table |
|---|---:|---:|
| Minimum degree five, 28 vertices | 1,204,737, including 377,024 beyond degree eight | 214 |
| Inverse deletion, 329,824 parents | 15,356,501 proposals, 79,397 fail the triangle test | 367 |
| Inverse flip, 1,204,737 parents | 8,553,661 proposals, 113,188 fail the triangle test | 0 |
| Two fours and no seven | 64,666 rooted completions | 81 |
| Two fours and one seven | 1,657,810 rooted completions | 0 |

Only 662 labelled records need a graph-specific energy test. Degree 8, 11 and 15 Legendre factors remove 474, 169 and 14. The solver is an untrusted source of integers. The [exact integer verifier](../sieve/engine/replay.cpp) checks the continuous bounds. Any other remaining set fails the final list comparison.

The last five rows are exactly 37, 40, 152, 221 and 264 in the order of [h6.txt](../maps/h6.txt), as checked by full adjacency words. The smaller archive [five.npz](five.npz) contains just their final witnesses. [five.py](five.py) calls the [angular verifier](../maps/fast.py), with the angle sum at each vertex and a different signed polynomial on each shared edge. All intervals are closed. The minimum positive surplus on the four alternatives exceeds 0.00025. On 221 there is a simultaneous bound
\[
 E(Y)-0.015\,G_\tau(Y)>U-0.019084,
 \quad |G_X-G_\tau|<10^{-7}.
\]
In particular \(G_X<1.273\). The [stationary comparison](../local/README.md) applies, giving the theorem. Neither the global search nor the final comparison restricts perturbations to a symmetric subspace.
