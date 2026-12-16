# Degree profiles from marked stars and link windows

All results here apply to an arbitrary triangulation $T$ of the hull of 28 stationary points with unordered Coulomb energy $E\le U=310.491543$. Use the [cap, exposure and crossing results](../caps/README.md), [incidence](../incidence/README.md) and [separator bounds](../separators/README.md) first. Write $M$ for the largest edge chord, $L$ for the number of edges longer than $.90$, $p$ for the number of contact pentagons and $n_i$ for the number of degree-$i$ vertices in $T$. A four is a vertex of degree four. Put $s=n_7+2n_8$.

**The full-domain calculation** improves the maximum number of fours to five. If there are five, at least five edges are longer than $.90$. Each entry below gives a lower bound for $L$ under the indicated hypothesis. The constraints are simultaneous.

| Hypothesis | Lower bound |
|---|---:|
| $n_4\ge5$ | 5 |
| $n_4\ge4,\ s\ge4$ | 2 |
| $n_4\ge4,\ s\ge5$ | 7 |
| $n_4\ge3,\ s\ge5$ | 4 |
| $n_4\ge2,\ s\ge6$ | 6 |

[wide.py](wide.py) filters all 927 incidence profiles using $n_4\le6$ and the new inequalities. It verifies [818 surviving count profiles](profiles.txt) on 69 degree profiles, before the independent [link test for long edges](LINK.md). In particular when $L=1$ the link test gives $n_7\le3$ if $n_4\ge2$. The numerical counts bound the search space. They do not establish realizability.

**The short-domain tests** in [check.py](check.py) give the following bounds. Here $n_8=0$ since a vertex of degree eight requires two long spokes.

| Bound on $M$ | Maximum $n_4$ | Maximum $n_7$ if $n_4=3$ | Maximum $n_7$ if $n_4=2$ |
|---|---:|---:|---:|
| $.870$ | 3 | 2 | 3 |
| $.875$ | 3 | 3 | 3 |
| $.890$ | 3 | 3 | 4 |

For $M\le.870$ the case $(n_4,n_7)=(3,2)$ requires at least two pairs of fours with a shared rim.

Run from the root with assertions enabled and python-flint. [Short](replay.txt) and [full-domain](replay-wide.txt) logs show the witness names, box counts and lower bounds.

~~~sh
python3 -B profiles87/check.py
python3 -B profiles87/wide.py
python3 -B profiles87/one.py
~~~

## Why shared rims give an exact pair count

Select any $m$ fours as marks. They are independent. Each link is an induced cycle and every 3-cycle is facial. A triangle containing a mark has two spokes and one rim, the edge opposite the mark. Classify faces as ordinary (role 0), marked with an ordinary face across the rim (role 1), or marked with a second mark opposite (role 2).

Let $X$ be a mark and $Y$ any non-neighbour. If two common neighbours $A,B$ are not adjacent, $XAYB$ is a chordless four-cycle. The singleton interior vertex on one side would be a four adjacent to $X$, impossible. Thus all common neighbours are pairwise adjacent, and there are at most two because the link of $X$ is an induced four-cycle. There are exactly two if and only if $Y$ is the opposite vertex across one rim of $X$. In fact $XAB$ and $YAB$ must be the two faces on the edge $AB$. These facts use the separator result on the whole hull.

Let $q$ count pairs of marks sharing a rim. There are $2q$ occurrences of role 2 and $4m-2q$ of role 1. In the short tests, a nonedge having at most one common neighbour is longer than $.97$ by [crossing](../caps/CROSSING.md). Every nonedge is longer than $.903$ by exposure. In the full-domain check we use $.903$ for all. The nonedge counts are exact.

| Type | Endpoints | Opposite across a rim | Count |
|---|---|---|---:|
| 0 | both ordinary | unrestricted | $\binom{28-m}2-78+4m$ |
| 1 | one marked | no | $m(20-m)+2q$ |
| 2 | both marked | no | $\binom m2-q$ |
| 3 | one marked | yes | $4m-2q$ |
| 4 | both marked | yes | $q$ |

Here ordinary vertices include the unmarked fours. The opposite vertices of an edge are nonadjacent since otherwise four vertices would form a complete graph, impossible with every triangle facial.

## Harmonic and angular prices

The JSON coefficients use scale $10^{12}$. The integer options and class lists are unscaled. Use the [two-class harmonic argument](../wedge/README.md) with class 0 ordinary and class 1 marked. At each positive harmonic degree the three entries $H_{00},H_{01},H_{11}$ give a positive semidefinite matrix, checked by the diagonal signs and determinant. Write $H_{ij}(r)$ for the corresponding Legendre sum in $1-r^2/2$. Subtract
$$
\frac12\big[(28-m)H_{00}(0)+mH_{11}(0)\big]
$$
from the constant contribution, and apply the remaining bounds to $1/r-H_{ij}(r)$.

For the five types of nonedges require the corresponding lower prices $c_0,c_1,c_2,c_3,c_4-\lambda r^2$, where $\lambda\ge0$ is the JSON field "L". The verifier uses rational Bernstein subdivision after multiplication by $r$. In each face use half the residual of each edge. Let $J(r)=\sum_j J_j[10(r-t_j)_+]^2$ with nonnegative coefficients at knots $.70,.74,.78,.80,.82,.84$.

* On an ordinary face subtract $J$ at all three edges. At role 1 add $J$ on its rim. The total of these changes is nonpositive.
* At role 2, with rim $r$ and spokes $x,y$, add $\lambda(r^2/2-x^2-y^2)$. The two changes on a shared rim sum to at most $-\lambda(r')^2$ for the opposite chord $r'$ between marks. This is the Euclidean quadrilateral identity, since the four squared perimeter lengths sum to at least $r^2+(r')^2$. Thus it is valid to include the full $c_4$ in the constant term.

At an ordinary vertex of degree $d$ record $k$ adjacent marks and $h$ shared rims incident to the vertex. In the cyclic list of neighbours the marks are nonconsecutive. A gap of two positions between successive marks corresponds to one shared rim at this vertex. Thus $k\le\lfloor d/2\rfloor$ and $\max(0,3k-d)\le h\le\min(k,\binom k2)$. The upper bound uses uniqueness of a shared rim per pair. An unmarked four has $k=h=0$. The three corner multiplicities at this vertex are
$$
(d-2k,\ 2(k-h),\ 2h).
$$
A label $(d,k,h)$ has three corner constants $u_i$ and a coefficient $\beta\le0$. Use $u_i+\beta\alpha$ for angle $\alpha$ in a face of role $i$. Enumerate all labels permitted by the stated inequalities and $k\le m$, and use each only where its multiplicity is positive. The final row in the coefficient table is reserved for the marked corner. In every face the verifier checks that the modified residual sum, plus the designated error allowance, is at least the sum of the three corner prices. It maximizes each corner price over eligible labels independently. At a given vertex use the one actual label when summing, so the angles contribute $2\pi\beta$.

## Projecting to global counts

For an ordinary vertex let $P=(d-2k)u_0+2(k-h)u_1+2hu_2+2\pi\beta$. The six dual prices multiply
$$
(2[d=4]+[d=5],\ [d=6]-[d=4]-[d=8],\ [d=7]+2[d=8],\ k,\ h,\ k[d\ge6]).
$$
The checker subtracts the largest positive shortfall of $P$ below this expression from the lower bound once per ordinary vertex. Summation gives the vector
$$
(12-2m+s,\ 16+m-2s,\ s,\ 4m,\ 2q,\ \text{at least }2m).
$$
The first three equalities follow from Euler and total degree 156. The last entry uses [the two high neighbours of each four](../core/README.md#2-a-boundary-argument-at-a-vertex-of-degree-four). Its price is nonnegative. At marks add $(4m-2q)u_1+2qu_2+2\pi m\beta$ using the final row.

This produces an affine lower bound in $s,q$ after adding the five nonedge terms, subtracting the harmonic diagonal and the face allowances in millionths with counts $52-4m,4m-2q,2q$. For fixed $s$ the calculation uses both endpoints of the $q$ interval, normally from zero to $\binom m2$. An enlarged interval may include impossible endpoints. Evaluating the affine expression there is safe. For the short test the two endpoints of the $s$ interval also suffice. We may use 9 as an upper endpoint by the incidence bound. All comparisons with $310.491543$ are rational. Decimal output is informational.

## Full intervals and arithmetic

On each long side $r$ with remaining sides $x,y$, [wide.py](wide.py) adds
$$
\ell-\mu(r)\frac{x^2+y^2-r^2}{xy}.
$$
The multiplier is nonnegative and depends on whether the edge joins two ordinary points or is a spoke. Both faces use the same multiplier, so the [signed-turn proof](../incidence/BOXES.md) justifies the subtraction. Deduct $2L\ell$ globally, including any extra per-long-side allowance. The test allows a spoke or a rim to be long, and also covers two long sides. Three long sides are excluded by [the supporting-triangle argument](../incidence/GEOMETRY.md).

The continuous checks use the [angular interpolation proof](../incidence/BOXES.md), including the exact same derivative bound for a weighted sum of angles. In the short cube $D\ge .25$ is checked at its eight corners. In mixed boxes the shared routine supplies the determinant tier and geometric discards. A pure second derivative of an edge half-residual has upper bound 20 by the univariate polynomial test. For a positive rim transfer add $200\sum J_j$. The ordinary subtraction is concave. For role 2 add $\lambda$. The price maximum at a corner is handled by applying the interpolation proof to each fixed label choice. Arb angle intervals use 96 bits. The upper rounding of prices uses the nonpositive angle coefficient, and signed multiples of $\pi$ are floored from rigorous lower endpoints. All scaled products are arbitrary-precision integers.

The optional fitting programs use only sampled inequalities. The proof uses the fixed data. The short data were fit with [refine.py](refine.py), the long variants with [global_fit.py](global_fit.py) and [warm.py](warm.py), and the integer proposals with [pack.py](pack.py). Search tolerances and the status reported by an optimizer have no role in the replay.
