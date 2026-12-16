# Shared triangle prices and graph-specific checks

The [short-edge proof](../core/README.md) uses just one table, [short850.json](short850.json), on the entire map cover. Two more tables [1](table1.json) and [3](table3.json) apply to the **full hull intervals** when there are zero or one fours. A fourth, [short900.json](short900.json), is for the follow-up through .90. Their integer coefficients are specific to 28 points. The proof and search draw on the transfer method in the user's 25-point workspace and the labelled energy inequalities of the [15](https://github.com/lukasliehr/Thomson-15-Points) and [16](https://github.com/lukasliehr/Thomson-16-Points) point proofs.

## One continuous calculation, millions of maps

Write \(r\) for chord length and set \(H(r)=\sum_{l\ge1}h_lP_l(1-r^2/2)\), with \(h_l\ge0\). Put \(g(r)=(1/r-H(r))/2\). Nonedges have \(r\ge .90\). The checker proves \(2g>c\) on this whole interval through 2, after clearing the denominator. The addition formula, including the diagonal, leaves a base cost of \(300c-14\sum_l h_l\) since there are 300 nonedges. Split the remaining edge costs as one \(g\) on each side.

Give every vertex **any** of three labels, with repeats allowed. Consider side \(a\) opposite vertex \(i\) in a triangle, with the other sides \(b,c'\), opposite vertex \(i'\) in the other triangle on \(a\), and endpoints \(j,k\). Write
\[
 C_i=\frac{b^2+c'^2-a^2}{2bc'},\qquad
 s_i=\arcsin\frac{2C_i}{\sqrt{4-a^2}} .
\]
Two identities are useful.
 
1. The spherical angle is \(\alpha_i=s_j+s_k\). Stereographically project from vertex \(k\) into its equatorial plane. The radii of the images of \(i,j\) are \(\sqrt{4-b^2}/b,\sqrt{4-a^2}/a\) and their distance is \(2c'/(ab)\). The cosine rule in this plane gives angle \(\pi/2-s_i\) at the projected \(j\) and \(\pi/2-s_j\) at the projected \(i\). The angle at the origin is the spherical angle at \(k\).
2. On the shared side, \(C_i+C_{i'}\ge0\). To see this, take the endpoints at \((p,\pm q,0)\) with \(p,q>0\). Write the opposite vertices as \((u_\pm,v_\pm,w_\pm)\) with \(w_-<0<w_+\), by radial projection. The supporting planes have slopes \(A_\pm=(p-u_\pm)/w_\pm\) in \(x+A_\pm z=p\), with \(A_+\ge A_-\) by support. The cotangent of the opposite Euclidean angle is \(\operatorname{sgn}(w_\pm)(p/q)A_\pm/\sqrt{1+A_\pm^2}\). Apply the odd increasing function \(x/\sqrt{1+x^2}\) again to obtain the cosines. This includes flat ties.

For labels \(z\), the price of a triangle is a verified lower bound on
\[
 \sum_{i\,\mathrm{cyclic}}\left(
 g(a)-p_{z_j z_k}(a) C_i
 -(\lambda_{z_j}+\lambda_{z_k})s_i
 -\operatorname{sgn}(z_i-z_{i'})W_{z_i z_{i'}}(a)\right).
\]
Here all subscripts on pairs are unordered. The function \(p\) linearly interpolates six nonnegative values at .73, .80, .87, .94, 1.01, 1.08 and is zero at .66, 1.15 and outside. For \(v=a-.75\) use \(W=w_1v+w_2v^2+w_3v^3\) in the sense of three stored coefficients multiplying \(v,v^2,v^3\), respectively. The signed transfers on the two sides cancel. By the second identity subtracting the cosine terms decreases the sum. The first identity and angle closure restore \(2\pi\sum_i\lambda_{z_i}\).

The three ordered pairs of opposite labels, encoded as \(3z_i+z_{i'}\), determine the triangle price. After sorting, this gives \({11\choose3}=165\) possibilities. The final strict inequality with all prices in units \(10^{-10}\) is
\[
 10^{10}E>B+\sum_i V_{z_i}+\sum_f T_f.
\]
The base is rounded down, and each \(V_u<10^{10}2\pi\lambda_u\). The threshold subtracted by [prices.py](prices.py) is 3104915430000. Only a strictly positive score is used. [labels.cpp](labels.cpp) and [scan.cpp](scan.cpp) start with a degree labelling and improve labels one at a time when useful. Every successful proposal gets a fresh exact evaluation. No global maximum over labels is needed. The 81 entries each have magnitude below \(2^{52}\) after adjustment. Sums, incident differences and individual updates therefore fit signed 64 bits.

## Continuous validation

[verify.py](verify.py) uses scale \(10^{12}\) for \(h,c,\lambda,p,W\). Set \(A=a^2,B=b^2,C=c'^2\),
\[
 F_q=4AB-(A+B-C)^2-qABC,\qquad R=\sqrt{F_1}.
\]
The circumradius is \(abc'/\sqrt{F_0}\). Thus it is safe to reject a box with \(F_{1/.546^2}<0\). The radius bound follows from the support theorem for the wider runs, and directly from side lengths in the short proof. Enclose \(F_q\) by its midpoint value plus the interval gradient in \(A,B,C\) times the centered displacements. Only use derivatives of the angles on a box with \(F_1>0\).

Writing \(s_a\) for the quantity at the corner opposite \(a\), differentiation gives
\[
 R\,\partial_a\sum s=\frac{a(B+C-A)}{4-A},\quad
 R\,\partial_a s_b=\frac{A+B-C}{a},\quad
 R\,\partial_a s_{c'}=\frac{A+C-B}{a}.
\]
Combine common coefficients before interval evaluation to avoid cancellation. The derivative of \(g\) is \((-1-r^2H'(r))/(2r^2)\). The polynomial numerator is expanded over the rationals at the midpoint and the absolute nonconstant coefficients are summed after scaling by the radius. The other functions are elementary. Each table entry must be strictly exceeded by the expression at the center plus the interval gradient times centered displacements. Otherwise the checker splits, checking both halves. Boxes are cut at all spline knots. The sorting restriction only orders variables within equal states. Only offline discovery may adjust a table. The proof calls the verifier with adjustment disabled and the required width explicitly.

## Pair factors and angles

For each remaining record and degree \(l\) choose a real matrix \(F_l\). The product of its Gram matrix with the Legendre kernel under the trace is nonnegative. With \(Z_l=F_l^\mathsf{T} F_l\) this proves
\[
 E\ge-\sum_l\operatorname{tr}Z_l+
 \sum_{i<j}\min_{r\in I_{ij}}\left(1/r-2\sum_l Z_{l,ij}P_l(1-r^2/2)\right).
\]
The three [search](engine/search.cpp) passes propose integers in units \(2^{-17}\). They are compiled separately from [replay.cpp](engine/replay.cpp). The only input from floating point is the proposed array, which may be rejected.

In the pair passes edges have \(.562\le r\le M\), nonedges have \(.903\le r\le 2\), and nonedges without a common neighbor have \(r\ge1.14\). If there are at least \(k\) common neighbors, use the smaller of three and the actual count. With \(a=1-M^2/2\), \(b=1-.562^2/2\), Cauchy–Schwarz on the sum of the endpoints against the sum of those neighbors gives \(t_{ij}\ge2ka^2/(1+(k-1)b)-1\).

[table.py](engine/table.py) calls [the Bernstein table routine](../maps/check_exclusions.py) to enclose the one-variable minima. Clear the chord denominator and take the lowest ratio of corresponding Bernstein coefficients against the positive denominator. Trial factors are bounded by 4, and the checker rejects a sum of absolute multipliers above \((2^{63}-1)/(2\cdot2^{25}+1)\). The tables are floored at scale \(2^{25}\) with a lower correction for negative multipliers. The trace and each inner product fit signed 64 bits by the factor bound, maximum degree 15, rank 16 and order 28. The sum of 378 minima and the scaled final comparison fit signed 128 bits. The [angular proof](../maps/README.md) gives the final improvement by putting the three sides of each face back together. The supplementary test on the last eight rows uses [the crossing argument](../caps/CROSSING.md) to replace .90 by .97 for nonedges with just one common neighbor. Other nonedges with positive codegree use .903 there. It only uses this stronger rule for \(M\le.90\).

## Scope of the larger run

The [separator proof](../separators/README.md) supplies the cycle restrictions beyond .85. The same parent construction as [the core](../core/README.md) covers every triangulation with at most one four. With no length restriction beyond the support theorem, the first two tables leave 7,104 records with no four and 19,421 with one. To obtain the entire list run `python -B verify.py survey --jobs 4 --out output/frontier`. The output can have repeats. With \(M\le.90\), the additional table leaves 2,888. Of these, 189 are covered by the separate [degree-five-and-six theorem](../maps/README.md). The other 2,699 receive exact pair tests on each of the two domains.

| Maximum chord | Rows after degrees 8, 11, 15 | Different adjacency classes | After ordinary angles | After strengthened intervals |
|---|---|---:|---:|---:|
| .87 | 931, 75, 27 | 9 | 0 | 0 |
| .90 | 2,512, 919, 373 | 237 | 8 | 3 |

The [two output files](../pending/) are checked line for line against a fresh run in the survey. They are inputs to `python -B verify.py angular --jobs 4`. [finish.py](finish.py) derives all adjacency lists, tries oriented faces at minimum-degree vertices and labels by walking successive triangular faces. A match compares the complete lists after relabelling. The two [archives](e870.npz) [of witnesses](e900.npz) store factors, angles, transfers and the actual graph strings. The [eight further tests](last.py) use [extra.npz](extra.npz). The three remaining mixed graphs are lines 19, 22 and 205 of [left900.txt](../pending/left900.txt), numbered from zero. The first is also excluded through .885. [labelling.py](labelling.py) checks explicit labellings relating them to the candidate. At most three diagonal replacements suffice.

The numerical search code for the larger run is optional. [train.py](train.py) and [short.py](short.py) fit the global tables. [angles.py](angles.py), [refine.py](refine.py) and [strong.py](strong.py) fit successive angular proposals using SciPy and the [fit kernel](../maps/search/fit.cpp). The fitted data are already present. The replay uses the three fast untrusted pair searches and requires no numerical optimization packages.
