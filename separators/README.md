# Short separating cycles on the full hull domain

Use \(U=310.491543\), stationarity, the [separation, support and exposure proofs](../caps/README.md) and [faciality of all 3-cycles](../incidence/VALENCE.md). No maximum-edge hypothesis is added here. For any triangulated hull \(T\), let \(n_d\) count vertices of degree \(d\).

**Results.** A separating 4-cycle has one vertex on one side. A 5-cycle has at most three on one side. Fours are independent, \(n_4\le6\), and any four has at least two neighbors of degree six or more. The last two local implications about neighbors use [the boundary count in the core proof](../core/README.md#2-a-boundary-argument-at-a-vertex-of-degree-four). For a cycle with a chord on a given side, that chord cuts the disk into smaller polygons. For a quadrilateral these are facial triangles. For a pentagon they are a facial triangle and a quadrilateral. If the opposite disk contains at least four vertices, the small quadrilateral must have at most one on its cut-off side. Thus the chordless cases suffice.

[check.py](check.py) proves the following lower bounds, rounded down, on the indicated contrary hypotheses. The five tests extend the earlier 25-point separator calculations to 28. Here the pentagon test works already at four vertices per side.

| Witness | Contrary hypothesis | Lower bound |
|---|---|---:|
| [3](cert3.json) | A chordless 4-cycle has at least three vertices in the disk of smaller area | 310.81065 |
| [2](cert2.json) | That disk has exactly two vertices | 310.52339 |
| [41](cert41.json) | A chordless 5-cycle has at least four vertices in that disk, mean arc length at most 1.02 | 310.50749 |
| [42](cert42.json) | The same, mean arc length at least 1.02 | 310.52424 |
| [7](cert7.json) | Seven specified independent fours | 310.49401 |

## The perimeter constraint

Let \(I,O\) be the smaller-area and larger-area disks of a chordless cycle of size \(k\). Each side of the cycle belongs to one incident triangle on either side. Each such triangle has exactly one boundary edge. The \(2j+k-2\) triangles of a disk with \(j\) interior vertices therefore include exactly \(k\) boundary triangles.

For a face write \(T_f\) for half its spherical area. On the cycle we use
\[
 \sum_{f\subset I}T_f\le\sum_{a\text{ on boundary}}P(a).
\]
For a quadrilateral set \(P(a)=\arcsin(a^2/(4-a^2))/2\). Split along one diagonal. In a triangle whose adjacent sides have angular lengths \(x,y\), the half area is the absolute argument of \(1+\tan(x/2)\tan(y/2)e^{i\gamma}\), where \(\gamma\) is the included angle. This follows by the determinant formula for the solid angle. The product of tangents is below one, so the argument is bounded by the arcsine of the product. Apply the arithmetic-geometric mean inequality followed by convexity of arcsine to the two squared tangents. The two triangle areas bound the smaller disk even when the diagonal lies outside it, by signed area in their common open hemisphere.

For a pentagon put \(x(a)=2\arcsin(a/2)\). The [polygonal isoperimetric argument](../core/README.md#1-small-cycles-by-area-alone) applies, since \(.56<x(a)<1.16<2\pi/5\). If the mean arc length is \(x\), the half area is at most
\[
 5f(x),\qquad f(x)=\arcsin\big(\cos(\pi/5)/\cos(x/2)\big)-3\pi/10.
\]
The function is convex by composition. Use \(P(a)=l(x(a))\), where \(l\) is the secant on \([.56,1.02]\) or \([1.02,1.16]\). The mean is in that interval, although individual arcs need not be. Affinity gives the asserted sum bound.

## Face prices

Use the Legendre expansion \(H\), scalar residual \(g\), opposite plane cosine \(C_a\) and the signed angle quantities \(s_a\) from [the price calculation](../sieve/README.md). Each nonedge contributes a residual of at least \(c_n\) on \([.87,2]\), a superset of the proved interval. The local inequalities have the form
\[
 \sum_{a\subset f}\big[g(a)-p_a(a)C_a-\tau_{fa}(a)\big]>
 c_{t(f)}+\lambda T_f+\mu\left[\tfrac12\sum_{a\subset f\cap\partial I}P(a)
 -\mathbf1_{f\subset I}T_f\right]+\nu A_f.
\]
Here \(p_a,\mu\ge0\), and \(\tau\) is opposite across shared sides. The bracket times \(\mu\) has nonnegative total. The term \(A_f\) is the sum of spherical angles at the selected interior vertices in test 2, and zero in tests 3, 41 and 42. Hence
\[
 E>300c_n-14\sum_l h_l+\sum_t N_t c_t+2\pi\lambda+\nu\sum_f A_f.
\]
The data order is \(h_l,c_n,c_0,\ldots,c_3,\lambda,\mu\), then \(\nu\) if present, followed by spline values. All entries use scale \(10^{11}\).

In tests 3, 41 and 42 the four classes are internal to \(I\), internal to \(O\), incident to the boundary from \(I\), incident from \(O\). At minimum \(j\) their counts are \((4,40,4,4)\) and \((6,36,5,5)\), respectively. Increasing \(j\) adds two to the first count and subtracts two from the second. The checker requires \(c_0>c_1\). The first three spline rows weight sides internal to \(I\), internal to \(O\), or on the cycle. The last row transfers cost across the boundary with the positive sign inside. The knots are \(.80+.08j\) for \(0\le j<6\), with zero extensions one step further.

For test 2 the six inner triangles have seven nonboundary edges. The degree sum of the two interior vertices is seven plus one if they are adjacent. Minimum degree four forces adjacency and two fours. Their common neighbors are opposite on the four-cycle, since otherwise the other two boundary vertices could not be triangulated without a chord. More explicitly, each four has a length-two arc of the boundary in its link, and these two arcs partition the four sides. The two common neighbors are the arc endpoints. There are two triangles on the inner edge, four with a boundary edge inside, 42 ordinary exterior triangles and four exterior boundary triangles. Mark the interior points. The edge types are the inner edge, spokes to common neighbors, other spokes, cycle edges, exterior edges. The five corresponding nonnegative splines and two signed transfers are arranged as in the `pair` branch of [check.py](check.py). Spokes to a common neighbor transfer from the inner-edge triangle to the boundary triangle. Boundary transfers cancel as before. The angular contribution is \(4\pi\nu\). The angle at a marked corner with opposite side \(c\) is \(\pi/2+T_f-s_c\), while that of the other two corners combined is \(\pi/2+T_f+s_c\). These formulas explain the shifted constants and the sign of `eta`. The ten knots begin at .72 in steps of .05, extended by zero as above.

For test 7 use the [two-class harmonic argument](../wedge/README.md) with seven independent marked vertices. There are 24 ordinary and 28 marked triangles. The nonedge counts for classes 00, 01 and 11 are
\[
 \left({21\choose2}-(78-28),\ 7(24-7),\ {7\choose2}\right)=(160,119,21).
\]
The checker uses these counts. There are two nonnegative spline rows on ordinary and marked spokes. The angle sum at the marks contributes \(14\pi\nu\). No perimeter term or signed transfer is needed. The data are three 15-term coefficient lists, three nonedge prices, two face constants, \(\lambda,\nu\) and the two ten-entry splines.

## Interval arithmetic

The [mean-value test](../sieve/README.md#continuous-validation) is used with the same radius bound .546. To check a box intersecting the circumradius boundary, write \(D=F_{1/.546^2}\) in the notation there. The admissible side has \(D\ge0\). Along with checking the local slack \(z\) directly, the verifier can test \(z-tD\) with any chosen \(t>0\). A derivative ratio at the midpoint proposes \(t\). Its sign and the full centered interval calculation using that fixed value are checked. This often resolves an entire box cut by the boundary. All other inconclusive boxes are split. Search parameters only affect when an inequality is found.

The optional generator is `python -B separators/search/fit.py 3 2 41 42 7`. Run it in a scratch copy since it writes the JSON files. See [the geometry replay](../logs/geometry.txt) for the decisive computation.
