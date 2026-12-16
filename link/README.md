# Removing high degree profiles by charging link sectors

Fix a triangulated hull with maximum chord at most .90 at a stationary configuration of unordered energy at most 310.491543. Use the [incidence](../incidence/README.md) and [separator](../separators/README.md) results. Write \(f=n_4,s=n_7\). The degree counts from 4 to 7 are
\[
 n=(f,12-2f+s,16+f-2s,s).
\]
They satisfy \(f\le6,\ f+s\le8,\ f+2s\le14\). We will exclude **all \(f\ge2,s\ge4\)** and also \((5,3)\) with a single four-color table. This avoids generating the corresponding triangulations.

## Possible words at a vertex

Let a vertex \(x\) have degree \(d\) and cyclic neighbors \(x_i\). Use labels \(c(v)=\deg(v)-4\) and write \(a_i=c(x_i)\). There is no chord between nonconsecutive neighbors since all 3-cycles are facial. Fours are independent. If \(x\) is a four, at most two of its neighbors are fives. There is also the bound
\[
 6\le q=\sum_{i=1}^d a_i\le27-d .
\]

For the lower bound select every face incident with the vertex or any of its neighbors. The selected vertex set has \(2d\) internal edges and \(d\) internal triangles. The [boundary count](../core/README.md#2-a-boundary-argument-at-a-vertex-of-degree-four) gives \(q\) triangles with exactly one selected vertex and \(2d+q\) selected faces in total. If \(q\le5\) their boundary is a single simple cycle of length at most five. Both disks have at least four interior vertices, since the selected side contains all \(d+1\) selected vertices in its interior and the other has at least \(52-2d-5\) faces. This contradicts the small-cycle bounds.

For the upper bound count the adjacencies to the link from each vertex \(y\) outside the closed star. Write \(k_y\) for this number and \(b_y\) for the number of consecutive link pairs among these neighbors. Then \(\sum k_y=q+d\) and \(\sum b_y=d\). Every rim vertex has three neighbors in the closed star, and each rim edge has exactly one other incident triangle. If there are two separate blocks of link neighbors of \(y\), choose one vertex from each block. They are nonadjacent, and the 4-cycle through them, \(x\) and \(y\), has a gap on each of the two arcs of the link. The four-cycle lemma forces one side to have a single interior vertex. That side must contain one intervening link vertex, adjacent to all four boundary vertices since the cycle is chordless. This contradicts the gap. Hence \(k_y-b_y\le1\). Summing gives \(q\le27-d\).

## Turning face bounds into degree bounds

Use [the elementary triangle price proof](../sieve/README.md) with vertex labels \(0,1,2,3\). The checker validates all 816 entries of [f24.json](f24.json) over the continuous interval. There are no additional floating point tests in the argument. Each face state is a sorted triple of codes \(4c+c'\), where \(c\) is a corner label and \(c'\) is the opposite label across the far side.

At the central corner of triangle \((x,x_{i-1},x_i)\), **discard its own opposite label**. The other two codes are exactly
\[
 4a_{i-1}+a_{i+1},\qquad 4a_i+a_{i-2}.
\]
This follows from the adjacent triangles in the link. Thus a sector is described by the central label and this unordered pair. The sector no longer depends on the unknown vertex across the rim. [classes.py](classes.py) constructs all cyclic words up to rotation and reversal, leaving 1,301 possible words, 380 sector descriptions and 520 face states with three possible sectors.

Let \(w_{d,u,v}\) be any one list of the signed integers in [f24.dual](f24.dual), with \(d\) here denoting the central label. For every possible face state the checker verifies
\[
 \sum_{\text{three corners}} w_{d,u,v}\le T_{\text{state}}.
\]
Minimize the sum of those weights over each link word at a specified degree, then add its table vertex price. Call the resulting four integers \(b_4,b_5,b_6,b_7\). With table base \(B\) this proves
\[
 10^{10}E>B+n\cdot b .
\]
For instance, the first witness gives \(b=(7314089610,18566800921,29892959242,41429650117)\). At \((2,4)\) the right side exceeds the cutoff in these units by 49,521,082. Increasing \(s\) by one adds 210,532,554. The [replay](../logs/disk.txt) checks all required profiles. Its output lines use the best of three such inequalities. Failure to eliminate a profile leaves it for the [disk calculation](../disk/README.md).

## Reproduction

Run `python -B link/check.py` from the root with assertions enabled. [fit.py](fit.py) searches over harmonic coefficients, angle weights, transfers and sector prices by adding sampled triangle constraints. [post.py](post.py) rounds and lowers the table as necessary. [round.py](round.py) finds approximate dual charges, rounds to integers and repairs any excess by a uniform decrement. A new search can be tried in a scratch copy with a `tmp/disk` subdirectory.

~~~sh
python -B link/fit.py 2 4 900 18
python -B link/post.py link/f24.json tmp/disk/lp24_900.npy
python -B link/round.py link/f24.json 24 43 53
python -B link/check.py
~~~

The search parameters and the numerical solver play no role in the final bound. The verifier uses the fixed data, the interval calculation and integer sums.
