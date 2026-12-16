# Three directions for the 0.87 edge window

This note gives a further necessary condition and a proposed way to use it. It refers to the labelling in the [local comparison](README.md). Run

```sh
OPENBLAS_NUM_THREADS=1 python -B local/modes.py
```

## Verified restrictions

The 78 edges of the exact candidate split into seven orbits of its tetrahedral group. [modes.py](modes.py) verifies the partition under all twelve signed cycles. The representative pairs are
\[
 (0,16),\quad (16,18),\quad (4,27),\quad (4,20),\quad
 (4,23),\quad (4,11),\quad (0,9).
\]
The second orbit has six elements. Each other orbit has twelve. The last orbit \(\mathcal E\) has lengths between \(0.813761\) and \(0.813762\). The other 66 lengths are below \(0.722662\).

Write \(H=H_{24}\) as in the main proof. There is a three-dimensional subspace spanned by the columns of an \(84\times3\) matrix \(V\) with the following properties. Its vectors are tangent to the spheres and orthogonal to rotations. We have
\[
 0.999999 I\prec V^T V\prec1.000001 I,\qquad
 V^T HV\prec0.361834 V^T V,\qquad
 H+0.7VV^T\succ1.049 I .
\]
Thus all three Rayleigh quotients on the subspace lie below \(0.361834\), and every quotient on its orthogonal complement exceeds \(1.049\). Together with the [main Hessian test](README.md), the min-max principle puts exactly three tangent eigenvalues transverse to rotations in \((0.361833,0.361834)\). The remaining ones exceed \(1.049\).

The columns are obtained by projecting trial numerical vectors. To give the projection explicitly, let \(A d=(x_i\cdot d_i)_i\) and \(C d=\sum_i x_i\times d_i\). Then \(AA^T=I\), \(AC^T=0\) and \(CC^T=28I-X^TX=(56/3)I\). Hence the exact projection is \(I-A^TA-(3/56)C^TC\). The verifier uses Arb on the projected matrix and the displayed inequalities. It uses no assumption about accuracy of eigenvectors.

For any displacement \(d=Y-X\) decompose
\[
 d=Vw+z,\qquad V^T z=0,\qquad Z=z^T H z .
\]
For \(e=\{i,j\}\in\mathcal E\) define the row \(Q_e\) by \(Q_e d=(x_i-x_j)\cdot(d_i-d_j)\) and put \(a_e=Q_e V\). The twelve rows \(a_e\) have lengths between \(0.3077\) and \(0.3078\). At each tetrahedral vertex there are three such rows and the sum has norm below \(0.0112\). The convex hull of all twelve contains a ball of radius \(0.1565\) centred at zero. The verifier finds 20 strict triangular facets with the origin on their inner side, all with plane distance exceeding that radius. This attains the upper bound for 12 points, hence tests every face. Consequently
\[
 \max_{e\in\mathcal E} a_e w\ \ge\ 0.1565\,|w|.
\]
For \(B=H+10^4VV^T\succ0\) the verifier also checks \(Q_e B^{-1}Q_e^T<0.395^2\). Since \(z^T B z=Z\), Cauchy–Schwarz gives \(|Q_e z|\le0.395\sqrt Z\).

Suppose now that all twelve corresponding chords of \(Y\) have length at most \(0.87\). Project the changed chord onto the direction of the original chord, of length \(r_e\), to get \(Q_e d\le r_e(0.87-r_e)<0.0458\). This proves the joint condition
\[
 \boxed{0.1565 |w|\le0.0458+0.395\sqrt Z.}
\]
In particular if \(\|d\|_F\ge0.38\), then \(Z>0.0011\). Otherwise \(\|d\|_F^2\le1.000001|w|^2+Z/1.049\) gives \(|w|>0.378\), contradicting the box above. This implication uses no stationarity or energy bound.

## How to use the remaining interval

For the precise hypotheses of row 221 in the [map calculation](../maps/replay.py), its 0.85 bound gives \(G<1.273\), within the local threshold 1.33. In the 0.87 case the upper bound is \(G<2.285\). A different global minimizer in the latter case must therefore satisfy
\[
 0.38<D<0.50,\qquad 1.33<G<2.285,\qquad Z>0.0011 .
\]
Indeed \(G\ge D^4/12\) first puts \(D^2<6\), where \(D^2(28/3-D^2/2)\) is increasing. Its value at \(D=0.50\) exceeds \(2.285\). At least one edge must be above 0.85. By candidate symmetry it suffices to mark one of the seven representatives as the edge above 0.85. This reduction uses a simultaneous relabelling and orthogonal transformation and places no symmetry assumption on \(Y\).

The following is a proposal for the still-open part. Fit the angular bound for each of the seven marked windows and use the exact separation and nonedge constraints of the graph proof. If some branches still have \(G>1.33\), subdivide just \(w\) in the cube \([-0.501,0.501]^3\). Coordinates are linear in the full displacement, \(w=(V^TV)^{-1}V^Td\). Keep the 81 other coordinates in one quadratic-monomial calculation.

More precisely, take the lower polynomial \(\tfrac12 d^THd+T_3+T_4\) of the [two-endpoint comparison](README.md) with scalar bounds refitted for \(D\le0.50\). Some values of \(T\) then exceed 1. The scalar proof with \(s\ge0.562/r>0\) still works after replacing its guard by \(T>0\), \(\min(T,L)<1\), \(L,H>0\) in the notation of [scalar.py](scalar.py). This allows the same two pieces in \((t,\delta)\) with positive denominator.

For a box \(l_i\le w_i\le u_i\), the following polynomials, each of degree at most two in \(d\), must be nonnegative.
\[
\begin{gathered}
 0.50^2-\|d\|^2,\qquad \|d\|^2-0.38^2,\qquad
 (w_i-l_i)(u_i-w_i),\qquad Z-0.0011,\\
 (r_{\max,e}^2-r_e^2)/2-Q_e d-|d_i-d_j|^2/2,\qquad
 Q_e d+|d_i-d_j|^2/2-(r_{\min,e}^2-r_e^2)/2 .
\end{gathered}
\]
The last line uses the exact chord windows including the marked lower bound. One further inequality is \(Z-b\), where \(b\) is the square of the positive part of \((0.1565\min_{w\text{ in box}}|w|-0.0458)/0.395\). Subtract a sum of products \(g(d)\,d^TP_gd\) for the listed polynomials \(g\) and positive semidefinite \(P_g\). Add arbitrary multiples of the exact row equations \(x_i\cdot d_i+|d_i|^2/2=0\) by homogeneous quadratic polynomials. The result still has degrees two to four, so the existing 3654 monomials suffice. This would require new trial matrices and verification of the extra coefficients. No successful certificate for the whole 0.87 window is claimed.

