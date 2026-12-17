# One or two missing contacts

Assume a stationary configuration of unordered energy at most the certified trial energy. By the [pentagon proof](../fan2/README.md), every deletion from an actual hull triangulation is a quadrilateral diagonal and the deletions form a matching in the dual graph.

* At 77 contacts [one.py](one.py) excludes 13 of the 14 [marked classes](../single/orbits.txt). The only class left here has hull 370 with missing edge $(0,6)$, column 5 among the 378 pairs. The [125 leaf checks](one.txt) have least certified surplus 4,875 billionths over $U=310.491543$.
* At 76 contacts [two.py](two.py) reduces 311 classes representing 697 placements to [21 classes](scores.txt) representing 81 placements. The three hulls are 370, 870 and 1235. Every missing diagonal has two degree-six endpoints with two degree-five opposite vertices. The [combined checker](../remaining.py) tests this on the full triangulations. Summing degrees gives twelve fives and sixteen sixes on each one.

The proofs use the [angular replacement identity](../matching/README.md) with one or two marks. Remove the marked edges to determine the exact number of common contacts for every nonedge of the triangulation. Apply the [Bernstein tables](../single/README.md) on the corresponding intervals. Use a separate signed turn for each long edge and the [support and determinant tests](../matching/README.md#interval-arithmetic). There are 52 face minima after each cancellation. All certificates have degree 24, rank 26. The [shared price routine](../matching/isolated_check.py) checks that the two incident faces per mark are all distinct. Its turn vector uses units of $2^{-14}$. Lower endpoints are rounded down in billionths.

In the one-mark archive the first two key entries give the hull and the pair column. Each following nonzero integer indicates the next cut on an ordinary edge. The column is the absolute value minus one. The two signs cover $[.56,.815]$ and $[.815,.90]$, with common grid index 1536. The [binary coverage test](../single/windows.py) enforces both children at every split, without a repeated edge on a path. Only the integer factors, multipliers and keys are needed.

For two marks, index the 78 hull edges lexicographically starting at zero. In [scores.txt](scores.txt) the first four fields match the degree-five-and-six rows of [last.txt](../matching/last.txt) exactly, including their multiplicities. Every row receives a score even if it stays open. Use the larger of the two lower bounds from these files. The [plan](plan.txt) uses the row number within each filtered hull, also zero-based. A line gives the hull, final initialization phase, a sequence of further fitting phases (a dash skips these), then the rows priced together. The checker removes each index once from the full required set. Grouped positions share coefficients. Their actual nonedge counts are priced separately by [twocheck.py](../matching/twocheck.py).

Numerical proposals start at the corresponding matching trial, with more time on coarse grids before moving to finer grids. [pairs.cpp](pairs.cpp) also skips negligible exponential weights in some optimization phases. These decisions affect the search only. The [replay](two.txt) used 243 sets of coefficients, with no numerical matrices stored for the two-mark calculation.

After the single-diagonal and matching stages, with matching proposals retained in tmp/match, run

~~~sh
python -B near/one.py 5
python -B near/two.py tmp/match 10
~~~
