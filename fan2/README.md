# Excluding pentagons

Assume stationarity and unordered energy at most the certified trial energy. Let $T$ triangulate the hull, $H$ consist of all chords through $.90$, and $L=78-|E(H)|$. **There is no pentagonal face of $H$.** Thus every missing edge is a diagonal of a quadrilateral, and the missing edges form a matching in the dual of $T$.

## Coverage and replay

The [fan calculation](../fan/README.md) shows that a pentagon would be unique, accompanied by $q=L-2$ quadrilaterals, $0\le q\le5$. Start directly from its [1,030 positions](../fan/remaining.xz) on 165 hulls. The [rooted relabelling test](../fan/rooted.py) compares full adjacency with the fan root and central triangle fixed. There are 838 representatives. All six values of $q$ are tested on **each**. This includes the ten [previously open pure pentagons](../fan/ANGULAR.md).

After `python -B fan/run.py 2` and the [matching calculation](../matching/README.md) with `--out tmp/match`, run

~~~sh
python -B fan2/all.py tmp/match 10
~~~

There is no need to run the earlier optional `fan/finish.py`. The [replay](replay.txt) took 473.7 seconds with ten workers on Worldstream. It checks 818 classes with the ordinary prices and 20 with free rates. The least certified surplus over $U=310.491543$ is **.001123**. The trial matrices from the matching directory serve only as starting values.

## The common bound

Use the [fixed central triangle and both fixed ears](../fan/ANGULAR.md#the-marked-angular-inequality) with harmonic factors of degree 24 and rank 26. The [checker](all.py) matches the [plan](plan.txt) to the entire sequence of rooted classes. Its first three columns are the hull index in [the 4,702-row catalogue](../residual/hulls.xz), the face index and the root position, all zero-based. The remaining two choose how many numerical fitting steps to perform in the two searches. A positive first count uses the initial factors in “adapt”, a negative one uses the smaller factors from “round”, embedded into the larger dimensions with small numerical perturbations. These signs have no role in the inequalities.

The [first search](full.cpp) applies the original marked-triangle optimizer on grids of 8, 12 and 16 points per side, allowing several optimization rounds on a fixed grid. The [original matching bound for a pentagon](../fan/boost.py) covers both long sides of the central triangle, the five fixed short perimeter sides and all 71 other edges as candidates for quadrilateral diagonals. In this test the signed turn uses $a=1$ throughout. For a nonzero second count use these same proposals as starting values for [a fit with one free rate per nonedge](flex.cpp), verified as follows.

## Nonedges with lost contacts

Delete the two fan diagonals from $T$ to obtain $A$. For a nonedge $ij$ of $T$ with both endpoints in the pentagon, there is a fixed path of two contacts along the perimeter. Use the chord floor $.903$ and Cauchy–Schwarz on that path.

For every other nonedge choose the first $k$ common neighbors in $A$, where $k$ is the count truncated to three. Of the resulting $2k$ incidences let $m$ count the edges selected as additional quadrilateral diagonals. The five perimeter edges are ineligible. Put $c=1-.90^2/2$, $a=1-1.078^2/2$ and $b=1-.562^2/2$. The scalar product $t_{ij}$ is bounded below by the maximum of
$$
 \frac{((2k-m)c+ma)^2}{2k(1+(k-1)b)}-1,
 \qquad \frac{2f c^2}{1+(f-1)b}-1,\qquad f=\max(0,k-m).
$$
Omit the first term for $k=0$. These follow by taking the product of the sum of the endpoints with the sum of all $k$ common neighbors, then with $f$ neighbors along intact contact paths. At most $m$ of the paths are lost. At least $\lceil m/2\rceil$ are lost, so when $k<3$ there are at most $k-\lceil m/2\rceil$ common contacts. Accordingly use the [chord floors](../fan/ANGULAR.md#other-edges-and-nonedges) 1.160, .970 and .903 for zero, one and two. For $k=3$ always use .903.

Write $P_{ij}(m)$ for the verified lower price of the harmonic residual on this interval. For any signed rate $r_{ij}$ put
$$
 B_{ij}=\min_m\left(P_{ij}(m)+m r_{ij}\right).
$$
The minimum covers zero through the number of eligible incidences in the chosen paths. This nonedge contributes at least $B_{ij}-m r_{ij}$. Add $B_{ij}$ to the base and subtract $r_{ij}$ from the price of **each** eligible edge on the chosen paths. Summing over the selected diagonals now subtracts exactly $m r_{ij}$. For a pentagon nonedge use its fixed bound and no rate.

[rates.py](rates.py) uses the [same Bernstein tables and rounding](../fan/ANGULAR.md#other-edges-and-nonedges) in units $2^{-40}$. Its adjusted edge prices enter the two [matching sums](../matching/README.md) in units $2^{-56}$, with the same nonpositive face prices. The fan itself uses zero turn multiplier in this second test. The potential quadrilateral diagonals have nonnegative individual multipliers from the [matching kernel](../matching/kernel.py), equal on both incident faces. This preserves the signed-turn inequality.

Both searches use 56 Bernstein pieces per nonedge interval. The angular stopping tolerances are 24 and 25 millionths, respectively. All interpolation losses enter the verified bound, including on the leaves where a tolerance stopped further subdivision. The checker floors each of the six final lower bounds in millionths and requires a positive integer in every case. The floating-point fits can vary across platforms and are never used as proof of a sign.
