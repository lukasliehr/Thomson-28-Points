# A tetrahedral equilibrium and two local comparisons for 28 charges

Write \(X\) for the exact configuration below and \(Y\) for any labelled set of 28 unit vectors in three dimensions. Count every pair once. Define
\[
E(Y)=\sum_{i<j}|y_i-y_j|^{-1},\qquad
D=\min_{O\in O(3)}\|YO-X\|_F,\qquad
G=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2 .
\]
The following results hold for every labelling. No graph or symmetry of \(Y\) is prescribed.

| Hypotheses on \(Y\) | Sufficient \(D\) | Alternative sufficient \(G\) | Conclusion when \(D>0\) |
|---|---:|---:|---|
| Unit vectors | \(\le 0.275\) | \(\le 0.70\) | \(E(Y)>E(X)\) |
| Stationary, every pair distance \(\ge 0.562\) | \(\le 0.380\) | \(\le 1.33\) | \(E(Y)>E(X)\) |

In each row either distance test suffices. When \(D>0\), the rows have respective growth bounds
\[
 E(Y)-E(X)>\beta D^2(1-D^2/R^2),\qquad
 (R,\beta)=(0.275,0.099),\ (0.38,0.072).
\]
For \(0<G\) the following slopes \(c\) in \(E(Y)-E(X)>cG\) are also certified.

| Arbitrary \(Y\) through \(G\) | Slope | Stationary separated \(Y\) through \(G\) | Slope |
|---:|---:|---:|---:|
| 0.40 | 0.0035 | 0.70 | 0.0026 |
| 0.50 | 0.003 | 0.90 | 0.0024 |
| 0.65 | 0.00079 | 1.10 | 0.0013 |
| 0.70 | 0.00004 | 1.33 | 0.00004 |

A global minimizer exists by compactness, since collisions have infinite energy. It is stationary and has energy below 310.491543. The [global separation check](../caps/README.md) supplies the required lower bound on every distance. Consequently **it suffices to find one labelling with \(G\le1.33\) for each global minimizer.** An error at most \(0.059\) in every one of the 378 inner products would suffice, as \(378(0.059)^2<1.33\). The local comparison alone does not establish that such a labelling always exists.

The [three-direction test](MODES.md) isolates the lowest tangent modes and gives an extra restriction when the twelve longest candidate edges have lengths at most 0.87 in the competitor. It also describes the connection with the map exclusions.

## Replay

From the repository root, use Python 3.10+, NumPy, python-flint and a C++20 compiler supporting signed 128-bit integers. Run

```sh
OPENBLAS_NUM_THREADS=1 python -B local/check.py
```

This includes [candidate.py](candidate.py), which can also be run separately for just the equilibrium, its energy, the hull and the Hessian. The [unrestricted](certificate.npz) and [stationary](equilibrium.npz) archives store trial coefficients. [trial.py](trial.py) reconstructs an integer matrix and [check.py](check.py) checks its polynomial identity. [positive.cpp](positive.cpp) is compiled into a temporary directory on each run. The test machine used Python 3.12.16, NumPy 2.5.5 and python-flint 0.8.0. The [full replay](replay.txt) took 53.6 seconds with two threads. The proof uses the checked inequalities alone and is independent of convergence in any optimization.

## Equilibrium and geometry

The [Cambridge Cluster Database](https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/table.html) lists a candidate of energy 310.4915423 and symmetry \(T\). The coordinates here were obtained independently by optimization with that symmetry. The four-point and twelve-point orbits follow the [16-point construction](https://github.com/lukasliehr/Thomson-16-Points). A second twelve-point orbit makes four real parameters in all.

For \(u=(u_0,\ldots,u_3)\), normalize the three rows
\[
 (1,1,1),\qquad (u_0,u_1,1),\qquad (u_2,1,u_3).
\]
For the latter two, cyclically shift each by 0, 1, 2 places to the right. Within each resulting row use the four sign patterns \(+++,+--,-+-,--+\), in that order. Number the 28 rows from 0. For the parameter centre take the exact decimals in `PARAM` in [candidate.py](candidate.py). They start with
\[
 (-0.726566192461831,\ 0.262542639769314,\ 0.334946969428621,\ 0.116717632978859).
\]

For each of the four triples
\((i,a,b)=(4,0,2),(4,1,2),(16,0,1),(16,2,1)\)
let \(k=0,1,2,3\) respectively and put
\[
 F_k(u)=\sum_{j\ne i}\frac{x_{j,a}-u_k x_{j,b}}{|x_i-x_j|^3}.
\]
These are the two gradient components in a basis of the tangent plane at each moving representative. Tetrahedral rotations carry these components to the other points in their orbits. A threefold stabilizer forces the tangent gradient at each vertex of the fixed tetrahedron to vanish.

Use the closed box of sup radius \(\epsilon=10^{-132}\) about the parameter centre \(m\). With \(B=F'(m)^{-1}\), 576-bit Arb arithmetic verifies
\[
 \|BF(m)\|_\infty<\epsilon/4,\qquad
 |(I-BF'(u))_{kl}|<1/16
\]
on the box. Derivatives use \(\partial_a(p/|p|)=(e_a-p_a p/|p|^2)/|p|\). The map \(u\mapsto u-BF(u)\) sends the box into itself with Lipschitz constant at most \(1/4\). It has a unique fixed point there. This defines the exact stationary \(X\). The [coordinate table](candidate.txt) is within \(10^{-125}\) entrywise. The energy lies strictly between \(E_0\) and \(E_0+10^{-100}\), where

```text
E0 = 310.4915423582018490412778350807168821101621712695741929934570716111897230427383299656746852951042844697
```

Only the six internal chords of the first tetrahedron have squared length \(8/3\), so any symmetry permutes those four labels. This bounds the symmetry group by \(S_4\), and the signed cycles already give \(A_4\). Swapping the first and third coordinates fails to carry row 4 into the set, ruling out \(S_4\). The symmetry group is exactly \(T\). Sign cancellation and cyclic permutation yield \(X^T X=\mu I\) with \(\mu=28/3\).

There are 78 short distances in \((0.648226,0.813762)\). All other distances exceed \(1.062153\). Every triple of short sides is verified as a strict supporting triangle by taking a plane normal \(n\), height \(h=n\cdot x_i\) and checking \(h(h-n\cdot x_j)>0\) at each other vertex. The resulting 52 triangular faces attain the upper bound \(2\cdot28-4\). Hence their 78 edges are precisely all the short pairs. Vertices 0 through 15 have degree six and the other twelve have degree five.

## Alignment and Gram estimates

Apply an orthogonal transformation on the right so that \(X^TY\succeq0\). A singular value decomposition supplies this maximizing alignment for the trace. Write \(d=Y-X\), \(S=X^T d\) and \(B=d^T d\). Then \(S=S^T\), \(\|d\|_F=D\) and \(\sum_i x_i\times d_i=0\). By expansion,
\[
\begin{aligned}
 G&=\tfrac12\|YY^T-XX^T\|_F^2\\
 &=\mu D^2+\|S+B\|_F^2-\tfrac12\|B\|_F^2\\
 &=\operatorname{tr}((\mu I+S)B)+\|S+B/2\|_F^2+\tfrac14\|B\|_F^2 .
\end{aligned}
\]
Thus \(G\ge D^4/12\) and \(G\ge(\mu-D^2/2)D^2\). If \(G\le1.33\), then \(D^2<4\), on the increasing part of the second bound. Substitution of the two radii gives the two Gram thresholds. For \(D\le R\) one also has \(G\le (2\sqrt\mu+R)^2 D^2/2\) by the triangle inequality. Hence \(G/D^2\) lies in \([9.295,21]\) or \([9.26,21.1]\), respectively. The growth estimate as a function of \(D^2\) is concave, so checking the endpoints for each Gram cutoff gives the listed slopes. If \(G=0\) then \(D=0\), precisely orthogonal congruence in this labelling.

## Using the equilibrium equations at both endpoints

For each pair \(i<j\) use the abbreviations
\[
\begin{gathered}
 v=x_i-x_j,\quad e=d_i-d_j,\quad r=|v|,\quad
 q=v\cdot e,\quad U=|e|^2,\quad V=q^2/r^2,\\
 W_i=|d_i|^2,\quad p=W_i+W_j,\quad
 t=|e|/r,\quad z=q/r^2,\quad s=|v+e|/r.
\end{gathered}
\]
In particular \(s=|y_i-y_j|/r\), \(s^2=1+2z+t^2\) and \(|s-1|\le t\). Take \(\eta=0\) for the unrestricted comparison, and \(\eta=0.18\) for the stationary comparison.

Since \(x_i\cdot d_i=-W_i/2\), the spherical gradient at \(X\) paired with \(d\) yields \(\sum r^{-1}(-z-p/4)=0\). At \(Y\), \(y_i\cdot d_i=W_i/2\), so the analogous sum for a stationary \(Y\) is \(\sum r^{-1}(-(z+t^2)/s^3+p/(4s))=0\). The radial component of the ambient Coulomb gradient at a unit vector is minus half the sum of its reciprocal distances. This gives both identities directly.

Subtracting \((1-\eta)\) times the first zero and \(\eta\) times the second zero gives the exact difference
\[
 E(Y)-E(X)=\sum_{i<j}r^{-1}
 \left[F+\frac p4\left(1-\eta-\frac\eta s\right)\right],\qquad
 F=\frac1s-1+(1-\eta)z+\frac{\eta(z+t^2)}{s^3}.
\]
Here the second zero is unnecessary when \(\eta=0\). The choice of \(\eta\) reduces the cubic term relative to the quadratic while allowing a useful quartic bound.

[scalar.py](scalar.py) proves for each pair
\[
\begin{aligned}
 F &\ge (1-2\eta)\left(\frac{3z^2-t^2}{2}+a t^4-b z^2t^2+c z^4\right)
           +(1-3\eta)\frac{z(3t^2-5z^2)}{2},\\
 \frac1s &\le 1-z+A t^2+B z^2 \qquad(\eta>0).
\end{aligned}
\]
The columns of `abc`, divided by 1000, give \((a,b,c)\) and, when needed, \((A,B)\). The domain is \(0\le t\le T<1\), \(|s-1|\le t\). The upper \(T\) rounds up \(\sqrt2 R/r\). In the stationary case intersect this domain with an outward rounding of \([0.562/r,2/r]\) for \(s\). All endpoints are checked.

Put \(\delta=s-1\), so \(z=\delta+(\delta^2-t^2)/2\). For each sign of \(\delta\) let \(C\) be the allowed maximum of \(|\delta|\), clipped at \(T\). On \(0\le t\le C\) substitute \(\delta=\pm u t\). On \(C\le t\le T\) substitute \(\delta=\pm u C\), with \(0\le u\le1\) throughout. After multiplying the first inequality by \(s^3\) and the second by \(s\), on the first piece the residual polynomials divide exactly by \(t^4,t^2\), respectively. Linear rescaling of \(t\) to a second unit variable gives a polynomial on the unit square. Positive rational Bernstein coefficients, after alternating de Casteljau subdivisions where needed, certify the signs.

## One matrix comparison

Order the displacement components by point. Define the symmetric matrix \(H_\kappa\) by
\[
 d^T H_\kappa d =
 \sum_{i<j}\left(\frac{3V-U}{r^3}+\frac{p}{2r}\right)
 +\kappa\sum_i(x_i\cdot d_i)^2+\left|\sum_i x_i\times d_i\right|^2 .
\]
On tangent vectors perpendicular to rotations this is the spherical Hessian, by differentiating the reciprocal chord and adding the sphere multipliers. With \(\kappa=10^6\), the verifier proves \(H_\kappa-0.361833 I\succ0\) by strict diagonal dominance with positive diagonal after a trial congruence. Hence the tangent curvature transverse to rotations exceeds \(0.361833\).

For the energy comparison take \(\kappa=24\) and write \(\tau=(1-3\eta)/(1-2\eta)\), \(\gamma=\eta/(4(1-2\eta))\). The scalar bounds yield
\[
\begin{aligned}
 \frac{E(Y)-E(X)}{1-2\eta}
 &\ge \tfrac12 d^TH_{24}d+T_3+T_4,\\
 T_3&=\sum_{i<j}\left(\tau\,\frac{q(3U-5V)}{2r^5}
                 +\gamma\,\frac{p q}{r^3}\right)
              +10\sum_i(x_i\cdot d_i)W_i,\\
 T_4&=\sum_{i<j}\left(\frac{aU^2-bUV+cV^2}{r^5}
                  -\gamma\,\frac{p(AU+BV)}{r^3}\right)+2\sum_i W_i^2 .
\end{aligned}
\]
For the added normal terms, \(12(x_i\cdot d_i)^2+10(x_i\cdot d_i)W_i+2W_i^2=0\) on the spheres. The rotation term vanishes by alignment.

For \(d=F_0 w\), Arb verifies
\[
 \rho I\prec F_0^TF_0\prec1.000001 I,\quad
 F_0^TH_{24}F_0\succ\operatorname{diag}(\ell),\qquad
 \rho=0.999999,\quad \ell_i>0 .
\]
Here \(F_0\) and \(\ell\) are the archive entries `F` and `ell`. Write \(h=\sum_i\ell_i w_i^2\), taking \(\theta=0.275\) or \(0.315\), respectively. The final positivity test is for
\[
 (1/2-\theta)h+T_3+T_4+\frac{\theta\rho}{R^2}h\|w\|^2 .
\]
For \(0<D\le R\) this gives
\[
 E(Y)-E(X)>(1-2\eta)\theta h(1-\rho\|w\|^2/R^2)
 \ge \beta D^2(1-D^2/R^2).
\]
The checker verifies \((1-2\eta)\theta\min\ell_i>1.000001\beta\).

## Exact residual check

Use the 3654 monomials consisting of the 84 linear coordinates \(w_j\) followed by the 3570 products \(w_jw_k\), \(j\le k\). The diagonal for the \(h\) terms has entries \((1/2-\theta)\ell_j\) and \(\theta\rho(2-\mathbf1_{j=k})(\ell_j+\ell_k)/(2R^2)\). The matrix for \(T_3+T_4\) is the symmetric part of \(ZR_{\rm coef}^T\), with 784 columns per factor. The columns of \(Z\) represent \(U,V,W_i\) for all 378 pairs and 28 vertices. The rows assembled before transposition in `arrays` contain their respective multipliers in the displayed formulas. The cross terms \(UV,pU,pV\) are split equally between the two orders. This makes the quadratic-by-quadratic block of the exact product symmetric.

The matrix can be changed without changing the polynomial, for instance by redistributing \((w_i w_j)(w_k w_l)\) among different pairings. [trial.py](trial.py) uses the compressed factors to propose a symmetric integer correction \(K\). To check its polynomial is zero, pad each linear monomial with a symbol for 1, sort the four factors for each entry, encode in base 85 and sum entries by key, doubling off-diagonal entries. The exact integer test requires every sum to vanish. There are fewer than \(3654^2\) summands bounded by \(2^{32}\), so all sums fit signed 64 bits.

Add \(K/2^{26}\) to the matrix and let \(L=2^{40}\). For each entry of the diagonal and of both rectangular factors, Arb verifies a trial integer differs from the entry times \(L\) by less than one. NumPy proposes an integer Cholesky factor \(C\). The C++ test proves strict diagonal dominance with positive diagonal after scaling the matrix by \(L^2\) and subtracting \(CC^T\). For the rounded rows \(u,v\) of each factor the dot product error is at most \(\|u\|_1+\|v\|_1+784\). In the linear-by-quadratic block only one orientation contributes, and the halved bound includes two extra units for truncation. The diagonal rounding costs at most \(L\). The routine uses all nonzero column indices of every row of \(C\).

Every input integer is checked against \(2^{52}\). The row sums of absolute values over 784 entries fit signed 64 bits. Dot products have at most 3654 terms and magnitude of every partial sum below \(2^{116}\), within signed 128 bits. The error-adjusted residual entries are checked below \(2^{100}\) before row summation. Thus the sign conclusion does not depend on floating-point accuracy.

## Optional discovery

The matrix construction adapts the 27-charge workspace's `equilibrium` comparison. For 28, the second comparison inserts the force equation before fitting either scalar polynomial. One can choose \(a,b,c\) by linear programming on a grid in \((t,z/t)\), maximizing \(a-bm_2+cm_4\) for chosen moments of \(z/t\) in weak directions, and fit \(A,B\) by minimizing \(A+Bm_2\). Blend several such bounds, round to thousandths, then decrease \(a\) or increase \(A\) until the exact scalar tests pass. [search.py](search.py) reuses the shipped scalar tables alone and proposes new matrix factors by Douglas–Rachford iteration. The two commuting tetrahedral half-turns reduce this numerical search to four blocks. Verification checks the full matrix. [refine.py](refine.py) uses mpmath to regenerate the coordinate trial. Both optional scripts should run in a scratch directory with the checkout path saved in `root`.

```sh
export OPENBLAS_NUM_THREADS=1
python -B "$root/local/refine.py"
python -B "$root/local/search.py"
```

The search needs SciPy. Its output can vary with linear algebra libraries. To verify an alternate trial, substitute its archive in a scratch copy of `local` and replay the checker.

