# One pentagon with arbitrary additional quadrilaterals

Take a global minimizer or a stationary configuration of unordered energy at most the certified trial energy. Use the [full hull reduction](../residual/README.md), [angular incidence proof](../incidence/README.md) and [geometric bounds](../long/README.md). Let $H$ join all chords through $.90$, and triangulate the hull to get $T$. Write $L=78-|E(H)|$. At most one face of $H$ is a pentagon.

**If there is a pentagon, then $L\le7$, $n_4\le1$ and $n_7\le2$.** The two degree counts refer to $T$. There are at most five quadrilaterals in addition to the pentagon. The [first list](remaining.xz) covers 1,030 placements on 165 of the 4,702 input records. Before pricing there were 719,236 positions. This is a covering list. No existence of a realization is inferred.

The [optional graph-specific check](ANGULAR.md) reduces this list further. With no other nontriangular face it leaves ten rooted placements on just four triangulations, all with degrees five and six.

From the root after the existing geometry and full hull checks, run the following command with assertions enabled.

~~~sh
python -B fan/run.py 2
~~~

The [replay](replay.txt) verifies the four rational proposals, then constructs and prices every possible placement. The first three labels, the two ordered faces at a diagonal, and the dyadic interpolation method use the same conventions as the [single-quadrilateral calculation](../diagonal/README.md). Here the marked triangles share edges inside a fan, so their contributions have to be checked together.

## A full price on the opposite pair

Every missing edge $r$ in $T$ has two opposite vertices with chord $s$. These pairs are distinct nonedges of $T$, including in a pentagon. With the pentagon labelled cyclically and fan edges $02,03$, the opposite pairs are $13,24$. Distinct polygons cannot share an interior diagonal by strict convexity. Writing $x,y,x',y'$ for the four other sides of the two triangles, one has
$$
r^2+s^2\le x^2+y^2+(x')^2+(y')^2
$$
by subtracting four times the squared distance between the chord midpoints.

Use $\tau=9/8$. The [incidence proof](../incidence/README.md#angular-charges-by-role-in-the-hull-triangulation) allows any factor between zero and one multiplying the opposite correction. Here take the factor identically one. This includes the limit $r\downarrow .90$. [eight.py](eight.py) checks [one row](eight.json), with the three tolerances $(113,130,220)$ in millionths. The positive part of the pure second derivative of the opposite correction is bounded by $2\kappa$, covered by the earlier larger ceiling. For $w$ the last entry in the dual vector, use the four free rates $(\lfloor w/2\rfloor,2w,0,0)$ of that incidence inequality. The minimum over all degree distributions at $(L,p)=(8,1)$ is strictly positive by 7,586,814,498 units of $2\cdot10^{13}$ in the denominator, and both slopes are positive. Thus $L\le7$ in the pentagon branch.

## Three labels and the five pentagon vertices

For each of [new](new.json), [hard](hard.json), [two](two.json) take
$$
 H_*(r)=\sum_{l>0}h_lP_l(1-r^2/2),\qquad g(r)=(1/r-H_*(r))/2.
$$
All coefficients except the array P have scale $10^{13}$. Verify the nonnegative weights and the two inequalities
$$
 2g(s)>c,\qquad 2g(s)>c+\kappa(\tau-s^2)\quad (.903\le s\le2).
$$
Here $\kappa$ is the nonnegative entry “opp”. The harmonic addition formula gives the base $300c-14\sum_l h_l$. Charge a half residual to each incident face. On a long edge add to each incident face the term
$$
 \frac{\kappa}{2}(\tau+r^2-2x^2-2y^2).
$$
Their sum is at most $\kappa(\tau-s^2)$, already paid by the opposite nonedge.

Give every vertex any label in $\{0,1,2\}$. For a side $r_i$ let $a_i$ be the opposite corner label, $b_i$ the label across this edge, $t_i=3a_i+b_i$, and $\alpha_i$ the spherical angle at the corner. Use $d=r_i-.75$. A triple of transfer coefficients means a linear combination of $d,d^2,d^3$ in that order. Unordered pair indices in all arrays are lexicographic with repetition.

| Side | Transfer $W_i$ | Nonnegative multiplier $\mu_i$ |
|---|---|---|
| Short | “tr” at the unordered pair $a_i,b_i$ times $\operatorname{sgn}(a_i-b_i)$ | zero |
| Long in a quadrilateral | “tr2” with the same convention | “mu” at the two endpoint labels |
| Long in an ear | “special” at index $3a_i+b_i$ | “pmu” at the two endpoint labels |
| Long in the central triangle | negative “special” at $3b_i+a_i$ | “pmu” at the two endpoint labels |

Each multiplier uses three quadratic Bernstein coefficients on $[.90,1.092]$. The two transfers on any shared side cancel. The two multipliers agree, so the [signed turn](../incidence/BOXES.md) still gives a valid lower bound. On a triangle use the following price, with $x,y$ denoting the other two sides in the sum.
$$
 \sum_i\left(g(r_i)-W_i-\beta_{a_i}\alpha_i\right)
 +\sum_{i\,\mathrm{long}}\left(
 \frac{\kappa}2(\tau+r_i^2-2x^2-2y^2)
 -\mu_i(r_i)\frac{x^2+y^2-r_i^2}{xy}\right).
$$
The angular terms are restored by adding $2\pi\beta_a$ once at each vertex. The array P lists a verified lower price for each state at scale $10^{10}$.

* The first 165 entries are for all ordinary triangles sorted by the three codes $t_i$. This covers both an all-short triangle and either triangle of a quadrilateral.
* The next 405 are for an ear with the long side first and the other two codes sorted.
* The final 405 are for the central triangle with its long sides first, sorted by their codes. The remaining side is short.

All three lists are lexicographic within their stated orders. The LP proposals are dispensable. [check.py](check.py) proves the inequalities by [dyadic interpolation](../incidence/BOXES.md) and rational univariate Bernstein tests. A pure second derivative ceiling is 12 for $g$ by the polynomial test. Add the maximum absolute transfer second derivative over the two endpoints, the angular bound for the three chosen labels, $\kappa$ for the opposite term and the sum of the signed-turn derivative ceilings. At fixed corner labels all 27 triples of opposite labels are checked by a common maximum of the transfer sum plus the claimed price. A box can be ordered between equal corner labels of the same side type because all opposite codes are represented. The long-side interval is tested through 1.078. The constants for upper derivative bounds use 1.092.

## Finite sweep

The full hull list covers every pentagon because $n_7\le3$ was proved previously. [sweep.cpp](sweep.cpp) reconstructs all triangles and opposite vertices from the complete adjacency using [edges.cpp](../diagonal/edges.cpp). At each triangle, consider each of the three choices of common endpoint for the two long sides. Omit degree four at that endpoint because the contact degree is at least three. Find the two ear triangles by matching both endpoints and both opposite vertices. For each label choice the two ears and central triangle change their ordinary prices by the corresponding three differences. This needs no assumption on which other edges are long.

The code first tests an assignment common to many positions. Then it explores labels at each remaining placement. Unsigned shifts select starting labels and vertex orders. Every positive decision recomputes 28 vertex terms, 52 face terms, the base and the three adjustments in signed 64-bit arithmetic. As in the original sieve the 81 main terms have magnitude below $2^{52}$, with each adjustment below $2^{40}$.

The compressed list has one line per surviving placement. Its fields are the input adjacency word, the zero-based index of the increasing vertex triple in the lexicographic list of facial triangles, and the zero-based position of the fan root in that triple.

| $n_4$ | $n_7=0$ | $n_7=1$ | $n_7=2$ |
|---:|---:|---:|---:|
| 0 | 623 | 284 | 7 |
| 1 | 51 | 57 | 8 |
