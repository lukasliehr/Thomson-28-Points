# A second use of the four marks

Under the hypotheses of [EXPOSURE.md](EXPOSURE.md), take four distinct points \(X,Y,Z,W\). Suppose the shorter great-circle arcs \(XY,ZW\) meet in their relative interiors. With \(d=|X-Y|,e=|Z-W|\), [crossing.py](crossing.py) proves the following statements.

| \(d\) at most | \(e\) at most | Each of \(XZ,YZ,XW,YW\) is shorter than |
|---|---|---|
| 0.95 | 0.92 | 0.903 |
| 0.97 | 0.90 | 0.90 |

The bounds follow from the same [jets.json](jets.json) file as the exposure proof. The first calculation uses 596 boxes at the leaves, the second 1,172. The only other input is [certificate.json](certificate.json).

Two consequences for graphs follow from the geometry of the stated embeddings.

* In a hull triangulation with all edges of length at most 0.92, a nonedge of length at most 0.95 has two common triangulation neighbors. The nonedge crosses some drawn edge, and the four resulting sides are exposed by the 0.903 theorem.
* Suppose the 0.90 contact graph has geodesic faces with three to five distinct boundary vertices, each contained in an open hemisphere and strictly convex there. A noncontact of length at most 0.97 having at most one common contact must be a diagonal of a pentagonal face. A crossing of any contact would give two common contacts. The endpoints therefore lie in one face, and a quadrilateral diagonal already has both remaining vertices as common contacts.

For both consequences an arc of chord at most 0.97 cannot contain another vertex in its interior. Its angular length is less than \(\pi/3\), whereas the two parts would each have angular length greater than 0.562. An overlap of distinct drawn and tested arcs would likewise place a vertex in the interior of one.

## The intersection constraints

To test the contrary case, relabel the ends of the two arcs so that \(YW\) violates the strict upper bound. Use the six distances in order \(XY,ZW,XZ,YZ,XW,YW\). Let \(1-D,1-E\) be lower bounds on the first two products. Let \(R,S,U,V\) be upper bounds on the last four products in order. A common direction on the two arcs gives
\[
 qX+(k-q)Y=\mu Z+(1-\mu)W,\quad 0<q<k,\quad0<\mu<1.
\]
Taking products with \(X,Y,Z,W\) in order gives three upper inequalities and one lower inequality, for \(a=(q,\mu,k)^T\).
\[
 \begin{pmatrix}D&U-R&1-D\\-D&V-S&1\\S-R&E&-S\end{pmatrix}a
 \le\begin{pmatrix}U\\V\\E-1\end{pmatrix},
 \qquad (U-V,E,V)a\ge1 .
\]
If the last row is a nonnegative combination of the first three and that combination of the upper bounds is below one, the box is impossible. The checker uses exact rational matrix inversion. Before subdivision it applies this argument separately to each of six cuts on the initial box. These tests use just the upper chord limits on the first two pairs, separation on the next three, and the assumed lower bound on the final chord. A cut replaces one of these limits by its complementary endpoint test. All chord integers are in units of \(10^{-4}\).

## A change in the four velocities

The free incidence proof and the six pair terms of [EXPOSURE.md](EXPOSURE.md) are valid for **arbitrary unit tangents** at the four marks. For this obstruction, aim at a different linear combination of points at each vertex. Write \(x_0=X,x_1=Y,x_2=Z,x_3=W\) and put
\[
 N=\begin{pmatrix}
 0&0&2&1\\
 0&0&1&0\\
 2&1&0&0\\
 1&0&0&0
 \end{pmatrix},\qquad
 z_i=\sum_j N_{ij}x_j,\qquad
 e_i=\frac{z_i-(z_i\cdot x_i)x_i}{|z_i-(z_i\cdot x_i)x_i|}.
\]
Each velocity is \(ce_i\) and each harmonic shift uses its corresponding \(e_i\). With Gram matrix \(G\) set \(h=NG\), \(A_i=h_{ii}\), \(R_i=\sqrt{(hN^T)_{ii}-A_i^2}\). The code checks positivity of every radicand over each energy box. In a pair \(i,j\) use the four arguments of the same function \(W\).
\[
 t=G_{ij},\quad u=\frac{h_{ij}-A_it}{R_i},\quad v=\frac{h_{ji}-A_jt}{R_j},\quad
 s=\frac{(hN^T)_{ij}-A_i h_{ji}-A_j h_{ij}+A_i A_jt}{R_iR_j}.
\]
Consequently the expression \(P=B_0+\sum_{i<j}W(t,u,v,s)\) bounds \(E-U\) from below.

## Enclosing each box

Treat the six products as independent real variables on a rectangular box. Evaluate \(P\) at its exact rational center and enclose its gradient on the full box with Arb balls. The mean-value bound subtracts from the center value the sum of each interval radius times the maximum absolute value of the corresponding partial derivative. Strict positivity excludes the box. If both this and the linear intersection test fail, split a selected chord interval into two closed parts and verify both. Floating-point comparisons select the split only.

The gradient in `score` is reverse differentiation of the displayed formulas. The variables prefixed by `d` accumulate derivatives of the total score with respect to the named intermediate quantity. For instance \(dR_i\) receives \(-(u\,du+s\,ds)/R_i\) from this pair. After summing all six contributions, propagate through the square roots, then the diagonal entries \(A_i=h_{ii}\), then \(h=NG\). Add derivatives at entries \(ij,ji\) because each off-diagonal product occurs at both positions of the symmetric matrix. All expressions are defined on the full checked boxes. No assumption of positive semidefiniteness away from actual configurations is needed.
