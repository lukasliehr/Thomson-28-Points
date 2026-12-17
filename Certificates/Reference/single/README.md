# A shared angular bound for one quadrilateral

Use the hypotheses and 25,284 marked positions of [the residual calculation](../residual/README.md). The bound is for a stationary configuration of unordered energy $E\le E(X)<U=310.491543$. Suppose exactly 77 chords have length at most .90. Let $T$ triangulate its actual convex hull and let $e$ be the unique edge missing from the contact graph $H$. Thus $H=T-e$. Every other hull edge is a contact in this triangulation.

**Result.** Both degree four and degree seven are impossible. Only **17 marked positions on four triangulations** remain. The energy satisfies
$$
10^9(E-U)>-9,794,529,\qquad E>310.481748471.
$$
The [scores](scores.txt) are separate lower bounds on the 17 positions. They leave a gap to the candidate energy. None of these marks is asserted to be realizable.

| Row of [single.xz](../residual/single.xz) | Row of [h6.txt](../maps/h6.txt) | Possible missing pairs in that numbering |
|---:|---:|---|
| 20 | 11 | (3,13), (22,24) |
| 135 | 40 | (0,6), (9,18), (11,21), (13,23), (15,23), (16,18), (18,26), (23,27) |
| 188 | 65 | (9,19), (17,24), (21,23) |
| 350 | 152 | (2,3), (6,15), (11,22), (18,25) |

Both row indices start at zero. The [last checker](bounds77.py) compares the complete encoded adjacency words for each correspondence. In the first and third rows $r_e>.92$ by [the separate regular calculation](../maps/README.md) if that additional proof is used. The lower bounds here use the entire long interval on all four graphs.

| Check | Marks excluded | Marks remaining | Hulls remaining |
|---|---:|---:|---:|
| Shared degree 15, rank 16 | 21,108 | 4,176 | 152 |
| Shared degree 24, rank 24 | 3,073 | 1,103 | 53 |
| Individual degree 24 | 923 | 180 | 30 |
| [Stored individual witnesses](tail.npz) | 146 | 34 | 12 |
| [Binary subdivisions](windows.npz) | 17 | 17 | 4 |

## One set of coefficients for many possible long edges

Start with the [labelled harmonic and angular inequality](../maps/README.md). In unit-normalized Legendre coordinates put
$$
 Z_l=F_l^\intercal F_l,\qquad
 \psi_{ij}(r)=1/r-2\sum_l Z_{l,ij}P_l(1-r^2/2).
$$
Subtracting the harmonic squares gives a lower bound with constant $-\sum_l\operatorname{tr}Z_l$. Every nonedge contributes the minimum of $\psi_{ij}$ over its chord interval. Count common neighbors **in $H$ after deleting $e$**, truncating at three. For counts $k=0,1,2,3$ the lower chord endpoints are $1.16,.97,.903,.903$, by [the one-quadrilateral geometry](../residual/README.md#2-one-quadrilateral). For $k>0$ the lower endpoint on the inner product is $2ka^2/(1+(k-1)b)-1$ with $a=1-.90^2/2$ and $b=1-.562^2/2$, by Cauchy–Schwarz. For $k=0$ use $-1$. Denote the sum of these 300 minima by $N_e$.

For a face $f$ form the price
$$
 A_f=\min_{[.56,.90]^3}
 \left(\sum_{j\subset f}\left[\tfrac12\psi_j(r_j)+s_{fj}B_j(r_j)\right]
 -\sum_{i\in f} h_i\alpha_{fi}\right).
$$
Here $\alpha_{fi}$ is the spherical angle and $j$ indexes sides. Use the same signed polynomial transfers $s_{fj}B_j$, opposite on the two faces, as in the angular inequality. The polynomials have the form $b_1(r-.725)+6b_2(r-.725)^2$. When $f$ contains $e$, make a second price $A_{f,e}$ with these changes.

* Replace the interval on $e$ by $[.90,1.078]$. Use an independent polynomial on $e$ with the same opposite signs on its incident faces.
* Restrict to necessary supporting-plane and determinant bounds as in [the marked-face proof](../mixed/one/README.md#checking-the-exceptional-faces). Subtract $\kappa(L-.89)(u^2+v^2-L^2)/(2uv)$ for the long chord $L$ and the short ones $u,v$. The same nonnegative $\kappa$ is used on both faces. This is valid by the [signed turn lemma](../incidence/BOXES.md).

Now for any specified $e$ the lower bound is
$$
 E-U\ \ge\ C+N_e+\sum_{f\ni e}(A_{f,e}-A_f),\qquad
 C=-U-\sum_l\operatorname{tr}Z_l+2\pi\sum_i h_i+\sum_f A_f.
$$

This formula still holds when every price is replaced by its own certified lower bound, provided the subtracted ordinary price is **exactly the one included in $C$**. It then cancels and the marked price takes its place. There is no estimate on a difference of independent minima. For each configuration exactly 50 ordinary and two exceptional prices remain. Only the two marked prices and the common-contact intervals vary with $e$. This lets one set of harmonic matrices and angular multipliers cover up to 78 choices in a single calculation.

[fit.cpp](fit.cpp) seeks coefficients by maximizing a smoothed minimum of the bounds over the chosen marks. The first search uses relaxed nonedge ranges. The second search accounts for the nonedges that lose a common neighbor at each deletion. In both searches the numerical grids, derivatives, minimizer and stopping decisions have no part in the sign test. The [ledger](steps.xz) records which fits and subsets to try.

## Checking all prices

[batch.py](batch.py) and [check.cpp](check.cpp) use the [existing exact nonedge tables](../maps/check_exclusions.py), [angle interpolation](../maps/angles.cpp), [support and signed turn tests](../mixed/one/longface.cpp). The following changes make a large batch feasible.

* Harmonic factors are integers in units $2^{-21}$, and angle and transfer coefficients are integers in units $2^{-28}$. This makes the angle weights exact on the existing grid. A positive $h_i$ contributes $h_i\arccos(-\cos\alpha_{fi})-\pi h_i$. The constant part occurs with the usual vertex multiplicity, since changing a side's domain leaves each triangle's vertices unchanged.
* In the nonedge test let $z$ denote the integer row of coefficients of $1/r,P_1,\ldots,P_d$ at scale $2^{42}$. Write $z=1024 C+R$ with $0\le R<1024$. Each entry of the Bernstein ratio table $T$ is floored at $2^{25}$, with magnitude at most $2^{26}$. A lower bound in units $2^{-40}$ is
$$
 \left\lfloor\frac{\min_j(CT)_j+\sum_l\min(C_l,0)}{2^{17}}\right\rfloor
 -\left\lceil\tfrac12\sum_l R_l\right\rceil .
$$
  This uses $|P_l|\le1$ and $1/r<2$ for the dropped remainder. Before multiplying, the checker bounds $\|C\|_1(2^{26}+1)<2^{63}$. The final absolute entries are checked below $2^{53}$ before adding at most 300 of them.
* For every univariate face contribution, tabulate its basis values at the 2,049 grid nodes, floored at $2^{35}$. Compensate for every negative coefficient and floor at $2^{28}$. To bound its second derivative from above, multiply by $r^3$, express both numerator and denominator in Bernstein degree $2d+1$ on six intervals and divide corresponding coefficients by the positive denominator coefficients. Use the same sign correction with reversed direction for an upper bound, rounding the final maximum upward to tenths. This produces a separate upper curvature bound for every directed side.
* In the [weighted-angle curvature formula](../maps/README.md#rigor-of-face-minima), take $H=\max_{i\in f}|h_i|$ and $\delta=\max_{i\in f}h_i-\min_{i\in f}h_i$. The bound is linear in these two nonnegative parameters. The coefficients are rounded up to thousandths. The determinant floors are $1/4$ on ordinary faces and $.18$ on the tested exceptional boxes. For each quarter of the turn multiplier add 2 to the curvature on each axis. Indeed both $(3\cdot1.092-.89)/.56^2$ and $(1.092-.89)1.092^2/.56^4$ are less than 8.
* On a cube of $n$ grid steps use the least corner value minus the sum of the three upper curvature bounds times $(.34n/2048)^2/8$. The latter quantity is rounded upward in units $2^{-56}$. The exceptional axis has smaller spacing. The existing determinant test is applied before evaluating exceptional grid corners, and the supporting-plane test can discard infeasible cubes. Reusing the 27 nodes of a subdivision only saves work.

For the additional integer kernels the scale of the univariate coefficients is $2^{43}$. Their magnitudes are bounded by $256\cdot 2^{43}$, with at most 27 terms. The basis tables have magnitude at most $2^{40}$ for values and $2^{50}$ for second derivatives. Sums of products, the extra factor of ten and the directed rounding corrections fit signed 128 bits. The interpolation numerator is at most $60000\cdot340^2\cdot2^{56}\cdot2048^2<2^{127}$. Its quotient at the coarsest level is below $87\cdot2^{56}$, so the existing corner bound $38\cdot2^{56}$ still leaves the entire difference inside signed 64 bits. All trial coefficients are checked against the integer bounds before use.

## Subdivisions and lower bounds

The [first four passes](cached.txt) verify all positive witnesses needed to reach [34 surviving marks](left.txt). Each line gives the row in the residual list, the zero-based column of the marked pair in the lexicographically ordered 378 pairs, and the two endpoints.

In the last two archives a key starts with this row and pair column and the turn multiplier in quarters. Each subsequent nonzero token $s$ cuts the short edge with column $|s|-1$. A negative token chooses the interval $[.56,.815]$ and a positive token chooses $[.815,.90]$. These meet exactly at grid point 1536. Zeros only pad a key at its end. At every internal node the [checker](windows.py) requires a unique splitting edge and both children. It verifies all cut edges, with no repetition on a branch. Induction proves coverage of the original closed domain for the mark, independently of whether further cuts agree in sibling branches.

The [43 positive leaf checks](windows.txt) exclude 17 more marks, leaving [pending.txt](pending.txt). The [final archive](prices.npz) uses 35 leaves on this whole list. Four marks on regular map 40 have two or more leaves. The other marks use one leaf each. For every leaf take the floor of a lower Arb endpoint on $10^9(E-U)$ and subtract one. The [least integer per mark](lower.txt) is the fifth column of [scores.txt](scores.txt). This last step gives strict lower bounds also when a leaf fails to prove positivity.

## Replay

After the [geometry and marked-list prerequisites](../residual/README.md), from the reference directory run

~~~sh
python -B single/run.py 3
~~~

The driver regenerates trial factors for the first three passes, checks all assigned positions by the independent integer verifier, then reads the three stored archives. Temporary proposals are deleted on exit. Linux fork, GCC or G++ with C++20 and signed 128-bit support, NumPy and python-flint suffice. Keep assertions enabled. Trial arithmetic uses native floating-point instructions and can change on other machines. A failed trial halts verification.

A [fresh six-worker replay](../logs/single.txt) regenerated all proposals, ran the integer checks, verified both subdivision stages and reached the same 17 marks and energy bounds. The earlier recorded Worldstream run used four workers. It generated the trial factors separately, then replayed the first four passes with that temporary cache. The [212.49 seconds](cached.txt) cover the verification of those passes alone. The terminal checks ran separately. A rebuild reproduced both trial libraries byte for byte and 17 sampled fits exactly. These timing and reproducibility checks do not replace the integer sign checks.

The [combined index](../remaining.py) also compares the 17 surviving marked hulls by sorting the full relabelled adjacency after rooting at the endpoints of the missing diagonal. Two labellings with equal adjacency have a permutation that preserves the marked edge. This gives [14 representatives](orbits.txt). Its first column is the index in [the full hull catalogue](../residual/hulls.xz). The second column numbers the pair in the lexicographic list of all 378 pairs. The last field records any additional equivalent pair columns.
