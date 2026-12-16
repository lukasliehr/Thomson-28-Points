# A small price for each marked degree-four vertex

These certificates are part of the [short-edge theorem](../core/README.md). Let \(m\) vertices of degree four be marked. The only required global inputs are degrees 4 to 8, faciality of three-cycles, independence of fours, all chords at least .562 and all nonedges at least .903. The first three are proved directly by area in the short case. Write \(M\) for the largest edge chord in the hull triangulation.

| Data | Hypothetical event | Strict lower bound for \(E\) |
|---|---|---:|
| [q1](q1.json) | \(M\le .815,\ n_4\ge1\) | 310.49597 |
| [q2](q2.json) | \(M\le .843,\ n_4\ge2\) | 310.49219 |
| [q3](q3.json) | \(M\le .850,\ n_4\ge3\) | 310.50909 |
| [high](high.json) | \(M\le .850,\ n_4\ge2,\ n_7+2n_8\ge2\) | 310.49270 |

Each exceeds \(U=310.491543\). Only the last two are needed at maximum edge .85. [check.py](check.py) uses four small arrays totaling about 3 kB. The bridge to the enumeration is the last line. Without it, marking three fours alone would still leave many degree profiles in the two-four case.

## The two classes in the spherical harmonics

Class 1 consists of the \(m\) marks, class 0 of everyone else, including any unmarked fours. At degree \(l\ge1\), form a positive semidefinite matrix
\[
 H_l=\begin{pmatrix}h_{00,l}&h_{01,l}\\h_{01,l}&h_{11,l}\end{pmatrix},
 \quad H_{ab}(r)=\sum_l h_{ab,l}P_l(1-r^2/2).
\]
The checker uses the two diagonal inequalities and determinant. Factor \(H_l\) as the Gram matrix of two vectors and tensor these with the normalized degree-\(l\) harmonic vectors of the points. The squared norm of their sum is nonnegative. Subtract the diagonal, divide by two, and sum over degrees. Thus the contribution from all \(H\)'s to the unordered energy is bounded below by
\[
 -\tfrac12\left[(28-m)\sum_l h_{00,l}+m\sum_l h_{11,l}\right].
\]
On nonedges, \(1/r-H_{ab}(r)>c_{ab}\) is checked over \([.903,2]\). Since no marks are adjacent, the numbers of these pairs in classes 00, 01 and 11 are exactly
\[
 {28-m\choose2}-78+4m,\qquad m(24-m),\qquad {m\choose2}.
\]
Each edge contributes \(g_{ab}(r)=(1/r-H_{ab}(r))/2\) to each incident triangle.

## Why transfers across marked sectors help

A face containing a mark has two spokes and one opposite edge, called its rim. Spokes must be relatively short and rims relatively long to fit four angles around a mark. Use a nonnegative function \(J(r)=t\,[10(r-k)_+]^2\), with \(k=.78\) in the high test and .80 otherwise. Modify the sum of three \(g\)'s on each triangle as follows.

* An ordinary triangle loses \(J\) on all three edges.
* A marked triangle gains \(J\) on its rim if the other triangle is ordinary.
* If the two triangles on a rim are both marked, neither gains anything. Each of these triangles has a missed transfer.

The modified sum is no larger than the original. Each pair of marks causes at most two misses. Indeed, three common neighbors would include a path of three consecutive vertices in the four-cycle around the first mark. The two edges of that path form triangles with both marks. These four faces close the link at the middle vertex with degree four, contradicting independence. Thus there are at most two common neighbors and at most one common rim. Charge at most \(m(m-1)\) misses in total.

## Corner charges

Choose label 2 at the mark, label 0 for ordinary degrees 4 and 5, label 1 for ordinary degrees 6 through 8. This label is separate from the harmonic class. For each triangle of spherical angles \(\alpha_i\) and labels \(j_i\) the verifier proves
\[
 \sum g+\text{transfer}+\epsilon+\ell\,\mathbf1_{\rm miss}
 >\sum_{i=1}^3 (u_{j_i}+b_{j_i}\alpha_i).
\]
Here \(\ell\ge0\), and the per-face tolerances \(\epsilon\) in millionths are 110, 39, 180 and 64 in table order. Summing angles uses \(2\pi\) at every vertex. Put \(a(d)=\mathbf1_{d\ge6}\), and take the computed lower endpoint
\[
 P\le\min_{4\le d\le8} [d u_{a(d)}+2\pi b_{a(d)}-qd].
\]
Hence the total face contribution is greater than
\[
 (28-m)P+(156-4m)q+m(4u_2+2\pi b_2)-52\epsilon-\ell m(m-1).
\]
For \(d\ge6\) the term inside the minimum equals its value at 6 plus \((d-6)(u_1-q)\). In the high test \(u_1>q\), so the additional hypothesis permits adding \(2(u_1-q)\). No restrictions on the adjacency of vertices of degrees five through eight are used.

## Arithmetic and reproduction

The JSON lists have scale \(10^{12}\). Read three consecutive coefficient rows 00, 01, 11 of equal length \(D\), then \(c,u,b\) with three entries each, then \(q,t,\ell\). The degrees are 20, 24, 20 and 19. The checker expands \(P_l\) exactly and verifies each nonedge residual after multiplication by \(r\) using rational Taylor coefficients. It sorts labels and orders sides only between equal labels. For each allowed transfer sign it covers the three chord intervals, cutting at \(k\) first. It uses the interval derivative calculation in [the table proof](../sieve/README.md) with the added explicit derivative of \(J\). A lower bound must hold on each closed box. Floating point only selects a coordinate for subdivision. [The core log](../logs/core.txt) records 3,327, 2,088, 2,732 and 2,293 accepted boxes in execution order.

The fitter uses a finite sampled linear program, adding violated triangle constraints and the negative eigenvectors of candidate matrices. The fits are disposable. To regenerate, from the project root make a scratch directory named `tmp`. For (maximum edge in thousandths, marks, degree) equal to (815,1,20), (843,2,24) and (850,3,20), call `wedge.fit.price` with these three arguments and `N=48`. For the last call use `wedge.high.price(850,2,2,L=19,N=50)`. [pack.py](pack.py) rounds these proposals. Replaying a proposal requires the entire interval calculation.
