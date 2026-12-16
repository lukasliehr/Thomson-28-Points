# No hull vertex of degree eight

**Theorem.** For any stationary 28-point configuration with unordered Coulomb energy $E\le U=310.491543$, every triangulation $T$ of the actual convex hull has maximum degree at most seven. No upper bound on the number of missing contacts is assumed beyond the established [incidence inequalities](../incidence/README.md).

The proof uses the [cap and exposure estimates](../caps/README.md), [incidence and faciality](../incidence/README.md), [short separators](../separators/README.md), [marked stars](../profiles87/README.md) and [wide catalogue](../pending/distinct.xz). The catalogue is only needed when there is at most one four. The [full run](../logs/valence.txt) took 220.12 seconds after these prerequisites. No graph-specific fitting occurs in the replay.

## 1. One affine inequality over the full interval

Put $f=n_4$, $b=n_7$, $c=n_8$. Euler gives the degree counts
$$
(f,12-2f+b+2c,16+f-2b-3c,b,c).
$$
Use [the new table](v8.json), verified on $[.562,1.092]$ by [the ordinary three-label argument](../sieve/README.md). Label the five possible degrees by $(0,0,1,1,2)$ for **pricing**, and by $(0,1,2,3,4)$ for **counting**. In the [link construction](../link/README.md) use the counting labels, with codes $5a+a'$ for a corner and its opposite. When using the price of a triangle, translate both labels in each code to pricing labels, use base three and sort the three translated codes.

Here are two extra consequences of the [boundary count](../core/README.md#2-a-boundary-argument-at-a-vertex-of-degree-four). They are used only for the link inequality.

* A five with two neighbors of degree four has no neighbor of degree five. In the five-cycle the two fours are nonconsecutive, so any other rim vertex is adjacent to either one or both. Select the center and the two fours. The number of faces meeting this set in exactly one vertex is $5+8-4\cdot2=5$. Adding a rim five adjacent to $j\ge1$ selected fours creates $j+1$ new internal edges and $j$ internal triangles. The change is $5-4(j+1)+3j=1-j\le0$.
* A six with three neighbors of degree four has no neighbor of degree five. The fours alternate. The analogous initial count is six, and adding a rim five changes this by $1-2=-1$.

In each case the selected faces would have a nonempty boundary of length at most five, with at least four selected vertices in its interior. At most 13 triangles were selected, leaving more than enough faces on the other side for at least four interior vertices there too. This contradicts the small-cycle bounds.

The other word restrictions are independence of fours, their two required high neighbors, $n_8\le2$, and the [boundary bounds](../link/README.md) $6\le\sum(\deg(v_i)-4)\le27-d$ around a vertex of degree $d$. These bounds apply also to $d=8$. In particular the proof of the upper bound uses only the single consecutive block of neighbors in the rim for every exterior vertex.

[sector.py](sector.py) enumerates 13,618 cyclic words, 1,185 different sectors and 1,885 possible triples of codes. For every triple the sum of its three [integer sector weights](v8.dual) is at most the translated face price. Summing sector weights around each vertex and adding its table vertex price gives lower bounds
$$
(4266472888,17538345580,30876231332,44343027607,58066670327).
$$
With the table base this gives
$$
10^{10}(E-U)>-509192735+66013060 f+128910523 b+514667491(c-1).
$$
In particular two eights would force $E-U>.0005474756$. For one eight the same bound excludes $f\ge2,b\ge3$ and $f\ge4,b\ge2$.

## 2. A forced second ring at an eight

The preceding test and the marked-star bound $f\le5$ leave only ten profiles at $f\ge2$. For $f=2,3$ use $b=0,1,2$. For $f=4,5$ use $b=0,1$. There is just one eight. Choose it as root and take a [dihedral representative of its neighbor degrees](words8.py). The root link is an induced eight-cycle.

Each edge of this cycle has a unique opposite vertex on its outer side. At a rim vertex of degree $d_i$ the outer part of its link is a path joining the opposite vertices on the preceding and following rim edges. The path has $d_i-4$ edges. In particular at a four those two opposite vertices coincide.

To see that the concatenation is a simple second ring after these identifications, fix an exterior vertex $y$. Its neighbors on the first ring are consecutive. Otherwise two nonadjacent such neighbors, the root and $y$ give a chordless four-cycle. Choose them in different blocks, so both arcs have a gap. The singleton interior vertex forced on one side would be the sole intervening rim vertex there and would be adjacent to $y$, contradicting the gap. If $y$ touches both ends of a rim edge it must be its outer opposite by faciality. Three consecutive neighbors force the middle one to be a four, since the same vertex occupies both ends of its outer link path. Four consecutive neighbors would therefore give adjacent fours. These facts describe every possible repetition. A vertex seen at just one rim vertex cannot repeat within a simple link path.

The second cycle thus has $q=\sum_i(d_i-4)$ vertices, with $6\le q\le19$. The two rings and the root use exactly $9+q$ vertices. [cover.cpp](cover.cpp) inserts the remaining vertices and diagonals into a single disk by [the disk recursion](../disk/README.md). The root and its entire first ring are closed. Counts at degrees at least six, seven and eight can only increase. Their limits are $16+f-b-2c,b+c,c$ respectively. A closed vertex has its final degree. The other tests are the degree limits, independent fours, two high neighbors at each four, and two common neighbors of every edge, as in the earlier disk proof.

Price each completed graph with [the first](../sieve/table1.json) and [second](../sieve/table3.json) wide tables and the new table. The calculation made 3,256,820,659 recursive calls with 104,038,228 terminal visits including repeated or subsequently rejected records. It left zero graphs. At $f=0,1$ there are only 94 rows with an eight in the pre-existing wide catalogue. The new table eliminates all 94, 70 with the first label assignment and 24 after changing labels. No upper bound of .90 on the hull edges enters this argument.

## Replay

After global geometry and separators, run

~~~sh
python -B profiles87/wide.py
python -B sieve/run.py --broad --jobs 3
python -B valence/run.py 3
~~~

The [broad replay](../logs/broad.txt) verifies the two ordinary wide tables and compares every catalogue word. The final script validates the new table, checks the integer sector weights, and verifies both remaining graph families. The optional [fit](refine.py) uses the 94 rows together with 49 trial rows from the one-eight enumeration before the new table was added. The optional command `python -B valence/sector.py --generate` fits sector weights via SciPy. Only the stored table and the integer checks matter for validity.
