# The 78-contact theorem for 28 charges

Let \(X\) denote the [exact tetrahedral equilibrium](../local/README.md). Work with the unordered energy \(E(Y)=\sum_{i<j}\|y_i-y_j\|^{-1}\), let \(r_{(78)}\) be the 78th shortest chord, and put \(U=310.491543\).

**Theorem.** Suppose \(Y\) is stationary on the product of 28 unit spheres, \(E(Y)\le E(X)\), and \(r_{(78)}(Y)\le9/10\). Then \(Y\) is a relabelled orthogonal image of \(X\). No condition on the degrees, graph or symmetry of \(Y\) is needed.

This is a conditional theorem. The remaining global question is whether any minimizer can have fewer than 78 contacts through .90. A minimizer exists, is collision-free, and is stationary. Uniqueness and optimality would follow by excluding those remaining cases.

## 1. From an order statistic to a map

By the [marked-point estimates](../caps/README.md) every chord exceeds .562, the origin is strictly interior, and every chord at most .903 is an exposed hull edge. A sphere triangulation on 28 vertices has 78 edges. Consequently the hypothesis forces exactly 78 contacts. They constitute the entire hull graph, with triangular facets and no added diagonals. Conversely a triangulation with maximum chord at most .90 implies the contact hypothesis. Every triangle in the graph is facial. The [global geometry](../incidence/README.md) and [separator estimates](../separators/README.md) apply, giving independent fours, degrees four through seven, and the degree profile bounds used below.

On a nonedge, zero common neighbors forces chord above 1.14 by the common-contact test. Exactly one common neighbor forces chord above .97 by the [crossing argument](../caps/CROSSING.md). The shorter arc of a nonedge through .97 must cross a drawn edge, since it cannot contain another vertex by separation. The four sides of a crossing have length below .90, so the two ends of the crossed edge would be common neighbors. For any other nonedge use the exposed-edge threshold .903.

## 2. A single map cover

[triangle.py](../triangle.py) is the independent entry point for this theorem. It does not need the legacy .857 comparison or the wide list of 22,759 maps. It verifies the geometric inputs first. It then uses [census.py](census.py), combining two exhaustive constructions before fitting any individual graph.

* With no four, generate the [minimum-degree-five parents](../core/README.md#3-covering-all-the-maps) on 28 vertices. With one four, reverse either its deletion from a 27-vertex parent or a flip in a 28-vertex parent. The two high neighbors required by that argument follow from the full-width small-cycle estimates. The [same verified table](../sieve/short900.json) on all faces leaves respectively 1,033, 1,900 and 0 records.
* With two or more fours, first apply [link charges](../link/README.md), which rule out the profiles containing at least four sevens and the pair \((5,3)\). Use [two rings and disk insertion](../disk/README.md) on the other profiles. The same table leaves exactly 1,861 records. The option to emit those records stops the disk stage before its separate pair passes.

The generator in the first step is the bundled, unmodified plantri 5.8, whose completeness is trusted. The other steps have explicit coverage arguments. The 4,794 records include repeated rooted copies. Deduplication compares complete adjacency after relabelling. Equality is sufficient for a certified match, independently of whether every possible duplication is detected. There are 2,745 representatives in this run.

## 3. Price the pairs, then the triangles

The [direct pair calculation](narrow.py) uses the one-common-neighbor strengthening throughout. All numerical trial matrices are checked by a separate [integer executable](../sieve/engine/replay.cpp), using [exact Bernstein tables](../maps/check_exclusions.py) at degree 8, 11 and 15. The checks use the [labelled harmonic inequality](../sieve/README.md#pair-factors-and-angles). At positive common-neighbor count use at most three common neighbors in the Cauchy bound. Both the chord endpoints and divisions of each interval round outwards. A failed trial retains the row. The [observed passes](../logs/narrow.txt) leave 2,420, 699 and then [309 explicit records](last.txt). A changed terminal list fails the replay.

[resolve.py](resolve.py) independently matches full adjacency to 307 old and new angular witnesses and the two final graphs. It selects 82 witnesses from the regular list, 221 from the one-four or irregular minimum-five list, and four from the two-ring calculation. It rechecks the angular inequalities directly on the .90 domains using [fast.py](../maps/fast.py). Neither an earlier status flag nor agreement of hashes is a rejection. The [minimum surplus](../logs/resolve.txt) exceeds .000045. A negative margin on a coarse pass simply requests a finer subdivision.

## 4. The last two graphs

Both use the numbering of [h6.txt](../maps/h6.txt), starting at zero. Row 40 differs from the candidate by one diagonal flip. A [61-leaf cover](../mixed/check40.py) splits selected edges at .815 and checks every branch with signed angle terms and positive harmonic matrices. The smallest certified surplus exceeds .0004826. The exhaustive split is described in [the proof](../mixed/README.md).

For row 221, cut the twelve longest reference edges at .830. The graph automorphisms and 59 wildcard patterns cover all 4,096 binary choices. Only these twelve edges are cut. All other edges keep the full interval. The [verifier](../mixed/check221.py) proves a labelling with
\[
 G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2 < 2.468.
\]
The largest recorded upper bound is about 2.383546. This is a covering argument, with no assumption that the competing lengths agree on an orbit.

The [new local inequality](../collar/README.md) applies to any separated stationary competitor in the graph intervals from Section 1. It compares all displacement directions simultaneously through \(G_X\le2.480\) or aligned displacement at most .5193. It uses nonnegative quadratic multipliers on the chord bounds and unrestricted quadratic multipliers on the unit-sphere identities. Those products still have degree at most four. The [local verifier](../collar/verify.py) reconstructs the polynomial corrections, checks the scalar inequalities and verifies a single positive matrix by integer residual bounds. Thus a noncongruent competitor has energy strictly larger than \(E(X)\). This proves the theorem.

## Replay

From the repository root, on Linux with the [existing dependencies](../requirements.txt), GCC and G++ with OpenMP and signed 128-bit arithmetic, run

~~~sh
python -B triangle.py 3
~~~

The worker count defaults to three. Leave Python assertions enabled. Use a temporary directory with space for generated maps. The final result is a reduction to a nontriangular contact graph for a hypothetical different minimizer.
