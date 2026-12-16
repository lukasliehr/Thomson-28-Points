# Shorter cofacial chords and stronger common-neighbor bounds

Consider 28 distinct stationary unit vectors with unordered Coulomb energy at most \(U=310.491543\). The [earlier geometric checks](../caps/README.md) give separation above 0.562 and support height above 0.838. The following three improvements require no graph hypothesis.

| Conclusion | Previous bound | New bound |
|---|---:|---:|
| Longest chord in any supporting plane | \(<1.091345\) | **\(<1.078\)** |
| Shortest chord in any supporting triangle | \(<0.89\) | **\(<0.85\)** |
| Interval forcing a third point at both distances \(<0.90\) | \([0.876,1.140]\) | **\([0.876,1.160]\)** |

These hold for a global minimizer, including every choice of triangulation of nonsimplicial facets. In particular any nonedge of a hull triangulation with no common triangulation neighbor has product below \(1-1.160^2/2=0.3272\), using [exposure through 0.903](../caps/EXPOSURE.md). In the [0.90 contact embedding](../incidence/GEOMETRY.md), every quadrilateral has at least two boundary sides shorter than 0.85 and every pentagon has at least three. Indeed each triangle of the lift contains a side below 0.85. Only deleted diagonals are shared within the lift, and they exceed 0.90.

The conclusion leaves open configurations with stretched hull edges. In particular it does not imply the [short-edge hypothesis](../extend/README.md).

## Replay

From the repository root, after the [caps checks](../caps/README.md), run

```sh
python3 -B long/prove.py
python3 -B long/lens.py
python3 -B long/triangle.py
```

The [log](replay.log) is informational. The three tests require only NumPy, python-flint and the existing Python modules under `caps`. They can be used separately. Only the extension of the common-neighbor interval uses the preceding interval through 1.140.

## Common supporting-plane calculation

Let \(n\) be the outward unit normal, \(H\) the offset and \(B=1-H^2\). Mark two or three points in this plane. Each has velocity \(c(n-Hx)\) and all remaining points have zero velocity. Stationarity permits adding the first variation to the energy. A marked pair of chord \(d\) now contributes \((1+cH)/d\).

Use [the harmonic square completion and support formula](../caps/README.md), with the original minorant \(p_\ell\), free-point base \(B_m=m(mp_0-\sum p_\ell)/2\) and \(N_{\ell k}=(\ell+k)!/((1+\mathbf1_{k>0})(\ell-k)!)\). Each mark contributes a shift at degree \(\ell\), order \(k\), of magnitude with sign \(v_{\ell k}\sqrt{N_{\ell k}} B^{k/2}\) in the direction of its order-\(k\) azimuth. This gives a common test for a marked \(x\) and an unmarked \(y\) with \(r=|x-y|,\ u=x\cdot y,\ z=n\cdot y\).
\[
 1/r+c(z-Hu)/r^3+\sum_{\ell,k} v_{\ell k} P_{\ell}^{(k)}(z)A_k>m,
\quad
 A_0=1,\ A_1=u-Hz,\ A_{k+1}=2A_1A_k-B(1-z^2)A_{k-1}.
\]
Here \(m\) denotes an incidence floor. The routine `incidence` proves this on \(.562\le r\le 2\), \(-1\le z\le H\), \(B(1-z^2)\ge (u-Hz)^2\). It clears \(r^3\), then applies the exact transforms and directed Bernstein subdivisions of [height.py](../caps/height.py).

Rows in [pair78.json](pair78.json) and [triangle.json](triangle.json) begin with the height in millionths. The remaining entries are \(c,m,v_{\ell k}\) scaled by \(10^{23}\), in increasing positive degree with \(p_\ell>0\), and then increasing order from zero through that degree. Interpolate each coefficient linearly in height. Reduce the floor by 35 millionths in the pair proof. In the triangle proof reduce it by 320, 365 or 250 millionths when the lower endpoint is respectively below 0.850, in \([0.850,0.859)\), or at least 0.859. All inequalities are checked after these reductions.

### Two marks

[prove.py](prove.py) excludes \(d\ge539/500\). The inequality \(d^2\le4B\) and the existing support bound restrict \(H\) to \([0.838,0.8424]\). Let \(\alpha\) be the azimuth gap. The cost of the sum of the two shifts is
\[
 C=\sum_{\ell,k}\frac{v_{\ell k}^2 N_{\ell k}}{p_\ell}(B^k+C_k),\qquad C_k=B^k\cos(k\alpha).
\]
Use \(C_0=1, C_1=B-d^2/2\), \(C_{k+1}=2C_1C_k-B^2 C_{k-1}\). Thus the dependence on height and **chord** is polynomial, including when the angle is \(\pi\). With 26 free points, (1) of the caps proof gives
\[
 d(E-U)>d(B_{26}-U+52m-C)+1+cH .
\]
On each of eight slabs with lower height \(L\), test the right side for every \(d\) from 1.078 through a rational strictly above \(2\sqrt{1-L^2}\). All bivariate Bernstein coefficients are positive by exact rational computation on the full rectangle.

### Three marks

[triangle.py](triangle.py) assumes all three chords are at least 0.85. Their planar squared lengths sum to at most \(9B\) by subtracting the circle center and using the squared norm of the sum of three radius vectors. Thus \(H<0.87135\). The three cyclic azimuth gaps sum to \(2\pi\). Each has cosine at most \(1-0.85^2/(2B)<0\). Consequently all three gaps exceed \(\pi/2\) and each is below \(\pi\).

For one gap \(\alpha\), set \(X=\cos\alpha\) and \(d^2=2B(1-X)\). The lower bound on \(E-U\) is the mean over the three gaps of
\[
 V=B_{25}-U+75m+3(1+cH)/d-
 \sum_{\ell,k}\frac{v_{\ell k}^2 N_{\ell k}}{2p_\ell}B^k(3+6T_k(X)),
\]
where \(T_k\) is the Chebyshev polynomial. This follows by expanding the norm of the three shifts. A polynomial lower bound substitutes for \(1/d\) the degree-17 Taylor polynomial of \((2-2t)^{-1/2}\) at \(t=1-0.88^2/2\), evaluated at \(1-d^2/2\). The eighteenth derivative is positive and \(1+cH>0\).

Use \(-1\le X\le0\) and split each height slab in two. Following the [support calculation](../caps/README.md), floor the Bernstein coefficients at scale \(2^{26}\) and use directed de Casteljau subdivisions into 4,096 cosine cells. Each reversed angular bin \(i\le1024(1-\alpha/\pi)\le i+1\) receives the least bound of its possible cosine cells. The code clips the cosine upper bound using the lower height of the half-slab. Once a bin is empty all later bins are also impossible by monotonicity of cosine. Enumerate sorted triples whose index sum is 1021 through 1024. The sum of their bounds is strictly positive in every case. The signed 64-bit bounds of the earlier proof apply directly since each floored coefficient has magnitude below \(2^{60}\).

## Two nested restrictions for a pair without a common neighbor

[lens.py](lens.py) applies the two-mark inequalities and same-side corner argument of [pack.py](../caps/pack.py). This uses the nested-lens idea of the N=27 workspace. Assume a pair lacks a third point at both chords below 0.90, and write \(s\) for the larger chord from each free point to the marked pair. Thus \(s\ge0.90\).

| Pair interval | \(a\) | \(b\) | \(c\) |
|---|---:|---:|---:|
| \([1.140,1.154]\) | 0.920 | 0.976 | 1.024 |
| \([1.154,1.160]\) | 0.920 | 0.981 | 1.030 |

On each interval, two points with \(s\le b\) cannot belong to the same closed side of the great circle through the endpoints. Neither can two points with \(s\le a\) and \(s\le c\) respectively. For each of the two rectangle pairs, the code checks all pairs of corners on subintervals of width 0.0001. Their orthogonal projections are real and their same-side products exceed \(0.842078\). Separate concavity extends the comparison to all points in those rectangles, contradicting separation.

* If at most one free point has \(s\le a\), then at most two have \(s\le b\). Assign lower cutoffs 0.90 once, \(a\) once, and \(b\) twenty-four times, in increasing order of \(s\).
* Otherwise exactly two have \(s\le a\), one on each side. All other points satisfy \(s>c\). Assign 0.90 twice and \(c\) twenty-four times.

The four endpoint rows per interval in [lens.json](lens.json) are two pairs for these two cases in order. Force and shift entries have scale \(10^{14}\), with the same basis as in the earlier gap proof. Each case uses the corresponding sum of lower bounds in all five Bernstein layers. The replay reports a minimum surplus of approximately 0.002486.

## Optional searches

[find_pair.py](find_pair.py), [find_triangle.py](find_triangle.py) and [find_lens.py](find_lens.py) write numerical proposals in the working directory. Run them with Python in a separate scratch directory. The first two use [search.py](search.py) with cosine-spaced free-point samples to resolve narrow minima near the antipode. The last uses the earlier two-mark search. The proof does not use a solver. A test of a four-mark square without a supporting-plane restriction and exploratory five-mark annulus bounds did not yield a stronger uniform exclusion.
