# Global geometric restrictions for 28 charges

All distances are Euclidean chords of the unit sphere. Write
\[
E=\sum_{i<j}|x_i-x_j|^{-1},\qquad U=310.491543.
\]
[check.py](check.py) certifies
\[
310.34158765936984\le E_{\min}<U .
\]
For any configuration with \(E\le U\), the support in every unit direction exceeds 0.826. If the configuration is also stationary, the following statements hold simultaneously.

| Quantity | Certified statement |
|---|---|
| Separation | Every distinct pair has distance \(>0.562\), hence product \(<0.842078\). |
| Covering | For every unit \(n\), \(\max_i n\cdot x_i>0.838\). |
| Cofacial chords | Every chord in a supporting plane is shorter than 1.091345. |
| [Exposed edges](EXPOSURE.md) | Every pair at distance \(\le0.903\) is an exposed edge of the hull. |
| Common neighbors | If \(0.876\le d\le1.140\), some third point has both endpoint distances strictly below 0.90. |
| [Crossed arcs](CROSSING.md) | Crossing chords of lengths at most 0.97 and 0.90 force all four sides below 0.90. |

A global minimizer is collision-free and stationary. These statements therefore apply without symmetry, graph or generic-position assumptions. They do not prove global optimality of the trial configuration. In particular every triangulation of the hull contains the 0.90 contact graph, and each remaining triangulation edge has a path of two contacts joining its endpoints.

## Verification

Run the following from the project root using Python 3.10+, NumPy and python-flint. The [replay log](replay.log) used NumPy 2.5.5 and python-flint 0.8.0. Each step uses the conclusions of the preceding steps as needed. The numerical search scripts are optional.

```sh
python3 -B caps/check.py
python3 -B caps/check_cap.py
python3 -B caps/exposure.py
python3 -B caps/height.py
python3 -B caps/pack.py
python3 -B caps/crossing.py
```

The two-mark computation uses the force identity and harmonic square completion from “The opening of a pair” in [Thomson-15-Points](https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69) and “Two marked points and the neighbours of a point” in [Thomson-16-Points](https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be). The scalar, pair, three-mark and packing computations adapt the N=27 workspace calculations in `zonal`, `global`, `polygons` and `geometry3`. The [four-mark argument](EXPOSURE.md) adds stationarity at both obstructions to a supporting plane. All coefficients in this folder are for 28 charges.

## One energy inequality for all the tests

Use \(P_\ell(1)=1\) and real spherical harmonics \(Y_\ell\) normalized by \(Y_\ell(x)\cdot Y_\ell(y)=P_\ell(x\cdot y)\). Let
\[
H(t)=\sum_{\ell=0}^{15}p_\ell P_\ell(t),\quad
R(r)=1/r-H(1-r^2/2),\quad B_m=\tfrac m2(mp_0-H(1)).
\]
The integers in [certificate.json](certificate.json) have scale \(10^{14}\). The checker verifies nonnegativity of the positive-degree weights and of \(rR(r)\) on \([0,2]\) by Bernstein subdivision. For \(m\) points the internal energy is exactly
\[
B_m+\tfrac12\sum_{\ell>0}p_\ell\left|\sum_yY_\ell(y)\right|^2+\sum_{i<j}R(r_{ij}).
\]
In particular \(B_{28}=3879269845742123/12500000000000\). Normalizing each integer row of [trial.txt](trial.txt) gives the upper example, evaluated with 120-bit Arb balls at \(310.4915423582018533980622899649343\pm 9.40\cdot10^{-32}\). The residual on \(0<r\le0.459\) exceeds \(U-B_{28}\), proving the first separation bound.

In tests with marked points choose arbitrary tangent velocities \(V_i\) at the marks and zero velocities at the other \(m\) points. Adding the first variation leaves the stationary energy unchanged, replacing each pair energy by
\[
F_{ij}=1/r_{ij}+(V_i\cdot x_j+V_j\cdot x_i)/r_{ij}^3.
\]
Assign shift vectors \(Q_{i\ell}\) at the marks, zero for degrees without a positive weight and for degree zero. Put \(Q_\ell=\sum_i Q_{i\ell}\). Completing squares for the unmarked points gives
\[
E-U\ge B_m-U+\sum_{i<j\text{ marked}}F_{ij}
-\sum_{\ell:p_\ell>0,\ell>0}\frac{|Q_\ell|^2}{2p_\ell}
+\sum_{i\text{ marked},\ y\text{ free}}\left(F_{iy}+\sum_\ell Q_{i\ell}\cdot Y_\ell(y)\right). \tag{1}
\]
Any strictly positive lower bound on this expression excludes the tested case.

## Two marks for separation and common neighbors

Mark \(X,Y\) at distance \(d\). Put \(t=X\cdot Y\), \(T=1-t^2\), \(u=X\cdot y\), \(v=Y\cdot y\), and let \(r,s\) be the distances from \(y\) to \(X,Y\) respectively. Use velocities \(c(Y-tX),c(X-tY)\). Then
\[
 F_{XY}=(1+c(1+t))/d,\qquad F_{Xy}=1/r+c(v-tu)/r^3.
\]
The remaining term interchanges \(X,Y\). With \(w=v-tu\), \(L=T(1-u^2)\), define
\[
D_{\ell k}(u,v)=P_\ell^{(k)}(u)\,A_k,\qquad
(A_0,A_1,A_2,A_3)=(1,w,2w^2-L,4w^3-3wL).
\]
At \(X\) use the shift with evaluation \(\sum h_{\ell k}D_{\ell k}(u,v)\), and at \(Y\) interchange \(u,v\). The coefficient order is lexicographic in \((\ell,k)\) with positive degree and weight, \(\ell\ge 2k\). Take \(k\le2\) for separation and \(k\le3\) for the common-neighbor test.

For the norm calculation set \(\eta=Y-tX+\mathrm i(X\times Y)\). Both \(X\cdot\eta\) and \(\eta\cdot\eta\) vanish in the bilinear convention. By the addition formula the real part of the order-\(k\) derivative along \(X+\xi\eta\) evaluates to \(D_{\ell k}\). The polynomial formula on the sphere extends to this complex line, for example by division by the sphere equation in the last coordinate followed by evaluating at both real signs. At a single endpoint the resulting vectors are orthogonal with squared norms
\[
N_{\ell k}T^k,\qquad N_{\ell k}=\frac{(\ell+k)!}{(\ell-k)!(1+\mathbf1_{k>0})}.
\]
This follows by differentiating \(P_\ell(1+2T\xi\zeta)\) for a line and its conjugate, and \(P_\ell(1)\) for a line paired with itself. For the cross term the derivative line at \(Y\) gives \(u=t+\xi T,v=1\), so the Gram entry is \(T^j\partial_u^j D_{\ell k}(t,1)\), differentiating the first argument with \(t\) held fixed. These entries are implemented in `cost`.

For separation, exclude the four successive intervals with endpoints 0.459, 0.520, 0.550, 0.560 and 0.562. Choose a closest pair, so both \(r,s\) are above the current lower endpoint. For each interval the force and shifts are constant. Divide the first three terms and the square cost on the right of (1) by 26 and add one free point's two incidences. This one-point expression has positive lower bound on the entire rectangle up to \(r=s=2\). The sum over all 26 points is therefore positive.

### Pairs without common contacts

Suppose no third point has both distances strictly below 0.90. The paired expression is symmetric, so the larger chord can always be taken as \(s\). The first four intervals of [gap.json](gap.json) use \(s\ge0.90\) for all 26 points. The last four use it twice and \(s\ge b\) another 24 times.

| Marked chord interval | \(b\) |
|---|---|
| \([1.030,1.085]\) | 0.944 |
| \([1.085,1.120]\) | 0.960 |
| \([1.120,1.130]\) | 0.971 |
| \([1.130,1.140]\) | 0.974 |

To see why, put \(T_0=0.842078\), \(A=0.595\), \(B=1-b^2/2\). Each point with \(s\le b\) has products in \([B,T_0]\times[B,A]\), up to a swap. In an orthonormal frame along \(X+Y,X-Y,X\times Y\), the first two coordinates are \((u+v)/\sqrt{4-d^2},(u-v)/d\). On either closed side the last coordinate has magnitude equal to the square root of one minus their squared norm. The dot product of two points on this side is separately concave in each point's two coordinates. It suffices to check pairs of rectangle corners. On each chord subinterval \([d_0,d_1]\) of width 0.001, [pack.py](pack.py) uses \(p=u+v,q=|u-v|\) and verifies at every corner
\[
Z=1-p^2/(4-d_1^2)-q^2/d_0^2>0.
\]
This guarantees reality on the whole rectangle by convexity of the squared norm. For each corner pair it checks
\[
pp'/(4-d_0^2)-qq'/d_0^2+\sqrt{ZZ'}>T_0
\]
by isolating the radical. Separation allows at most one point on each side.

### Bernstein checks for the two marks

Use the tangent minorant \(1/m+(t-1+m^2/2)/m^3\) of \(1/d\) with \(m\) the upper endpoint for separation, the midpoint for gaps. The factor \(1+c(1+t)\) is nonnegative. For gaps [gap_check.py](gap_check.py) interpolates the force and shift coefficients linearly in \(t\) between consecutive records of each interval. For both tests replace the scalar contribution including the cost by a low-degree Bernstein minorant. For separation keep the endpoint coefficients and take the largest middle coefficient of a quadratic whose elevation lies below the original coefficients. For gaps use a cubic matching endpoint values and derivatives, then subtract the largest interior excess divided by the combined two middle elevation weights from both interior coefficients. This gives a coefficientwise minorant on re-elevation.

After multiplying the incidence at \(X\) by \(r^3\), its degree in \(t\) is at most two for separation and four for gaps. Its expansion in \(s^2\) has three or four terms respectively. In each resulting Bernstein layer in \(t\) the desired bound after clearing positive denominators has the form
\[
 C r^3 s^3 +\sum_j [A_j(r)s^{3+2j}+A_j(s)r^{3+2j}].
\]
Here \(C\) includes the scalar share per free point. Use degree 33 Bernstein coefficients on each chord segment. The segment endpoints use the increasing map \(x^2(3-2x)\) applied to uniform subdivisions of \([0,1]\), then scaled to the chord interval. Normalize each row by the corresponding positive coefficient of \(r^3\). The result yields lower bounds for the original unmultiplied expression. With \(S=2^{24}\), let \(L,R\) be the floors after scaling the normalized \(A_j\) coefficients and normalized monomial coefficients by \(S\). Each product is at least \((LR+\min(0,L))/S^2\) since the monomial coefficient is nonnegative. The signed 64-bit bounds in [check.py](check.py) ensure the two orientations together have magnitude at most \(6(64S)(16S+1)\) or \(8(32S)(64S+1)\), both below \(2^{63}\). Rational arithmetic handles scalar terms. The sum of the appropriate 26 lower bounds is positive in every layer.

## Support height

[check_cap.py](check_cap.py) uses [cap.json](cap.json) with scale \(10^{12}\). It checks a separate positive-weight minorant with coefficients \(h_\ell\) and \(\sum_{\ell>0}q_\ell P_\ell(z)>m\) on \([-1,0.826]\). For a putative direction \(n\) of support at most 0.826 complete the harmonic squares using \(q_\ell Y_\ell(n)\). This gives
\[
E>378h_0-14\sum_{\ell>0}h_\ell+28m-\sum_{\ell>0:h_\ell>0}q_\ell^2/(2h_\ell)>310.494 .
\]
Consequently the hull contains the ball of radius 0.826 strictly inside.

Select a supporting facet at minimal offset \(H\), with normal \(n\). The ball of radius \(H\) lies inside the hull, so \(Hn\) is in this facet. Triangulate it and choose a closed triangle containing \(Hn\). Its three vertices are marks at height \(H\), with successive azimuth gaps \(\alpha_i\le\pi\) summing to \(2\pi\), since the projected triangle contains the circle center. Put \(B=1-H^2\). Use velocities \(c(n-Hx)\) at these marks. A marked pair at gap \(\alpha\) contributes \((1+cH)/\sqrt{2B(1-\cos\alpha)}\).

For a free point \(y\) and mark \(x\), set \(z=n\cdot y,u=x\cdot y=1-r^2/2\). Then \(z\le H\) and \(G=B(1-z^2)-(u-Hz)^2\ge0\). [height.py](height.py) reads [support.json](support.json). Each row has the height in millionths, then \(c,m,\beta_{\ell k}\) scaled by \(10^{23}\), in increasing positive degree with \(p_\ell>0\), and \(0\le k\le\ell\). Interpolate linearly in \(H\), reducing \(m\) by the specified `loss` times \(10^{-5}\). The free inequality is
\[
1/r+c(z-Hu)/r^3+\sum_{\ell,k}\beta_{\ell k}P_\ell^{(k)}(z)A_k>m ,
\quad A_k=[B(1-z^2)]^{k/2}\cos(k(\theta_x-\theta_y)).
\]
The polynomial recurrence starts at \(A_0=1,A_1=u-Hz\) with \(A_k=2A_1A_{k-1}-B(1-z^2)A_{k-2}\). The real harmonic addition formula in the frame about \(n\) gives the corresponding shift block \(\beta_{\ell k}\sqrt{N_{\ell k}}B^{k/2}(\cos k\theta_x,\sin k\theta_x)\), retaining just one coordinate at order zero. Thus in (1) the cost is the mean over the three gaps of
\[
 C(\alpha)=\sum_{\ell,k}\frac{\beta_{\ell k}^2N_{\ell k}B^k}{2p_\ell}(3+6\cos k\alpha).
\]
For \(0.826\le H\le0.838\) the checker verifies strict positivity of the mean of
\[
 B_{25}-U+75m+3(1+cH)/\sqrt{2B(1-\cos\alpha)}-C(\alpha).
\]
This proves the support bound. Every cofacial chord is at most the section diameter \(2\sqrt{1-H^2}\).

For the free test multiply by \(r^3\) and use Bernstein coordinates on the unit cube after substituting \(r=0.562+1.438t\), \(z=-1+(1+H)w\), and affine \(H\) in the slab. The tensor coefficients of the resulting difference \(F\) and of \(-G\) are floored at scale \(2^{26}\). Midpoint subdivisions use floored averages. A box passes if \(F>0\), \(-G>0\), or \(F-2^jG>0\) by the coefficient test for a selected \(-16\le j\le16\). After six splits reduce the height degree of both lower polynomials to two by the elevation minorant already described. [height_utils.py](height_utils.py) implements the exact starting transforms. Magnitudes start below \(2^{60}\) and stay below this under subdivision. Degree reduction with input magnitude below \(2^{51}\) has numerator bounded by \(3\cdot32\cdot31\cdot2^{51}<2^{63}\), and uses arbitrary precision otherwise. The new coefficients are checked against \(2^{60}\), the constraint against \(2^{40}\), so the multiplier test fits signed 64 bits.

For the marked expression use \(a=\cos\alpha\), Chebyshev polynomials for \(\cos k\alpha\) and the degree-17 Taylor polynomial of \((2-2t)^{-1/2}\) about \(t=1-0.88^2/2\) evaluated at \(H^2+Ba\). Its remainder is nonnegative by the positive eighteenth derivative, and \(1+cH>0\). The checker covers \(-1\le a\le0.51\), sufficient by separation. It uses two height and 4096 cosine subdivisions on every slab, then 1024 bins of \(\alpha/\pi\). Cosine endpoints use degree-18 and degree-20 alternating bounds with \(3.1415926<\pi<3.1415927\), taking \(\cos\pi=-1\) exactly. Take the least coefficient among all intersecting cosine cells. For the reversed bin indices \(i\le1024(1-\alpha/\pi)\le i+1\) the three indices sum to one of 1021 through 1024. The enumeration covers each sorted triple satisfying this condition. Sums of three coefficients below \(2^{60}\) in magnitude fit signed 64 bits.

## Optional searches

[search](search/) uses SciPy, Clarabel and CVXPY. Set `PYTHONPATH` to the absolute path of this `caps` folder, and run in a fresh directory. Run [discover.py](search/discover.py) first to generate `certificate.json`. [make_cap.py](search/make_cap.py), [optimize4.py](search/optimize4.py), [h_search.py](search/h_search.py) and [fit_pack.py](search/fit_pack.py) generate the other four inputs in the working directory. [direct.py](direct.py) contains the pair basis and the quadratic search. A fresh run reproduced all five JSON files byte for byte, including the scalar cap search where CVXPY warned of possible inaccuracy. Numerical results may vary by platform. The verifiers use only the saved integers.
