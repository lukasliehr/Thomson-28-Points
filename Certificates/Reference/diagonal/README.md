# One quadrilateral through .90

Write $T$ for a triangulation of the actual convex hull of a stationary configuration of unordered energy $E\le E(X)$, $H$ for all chords through $.90$, and $L=78-|E(H)|$. **If $L=1$, the marked pair $(T,e)$ is covered by [4,290 rows with 70,016 possible positions](remaining.xz).** In particular $n_4\le3$. The [candidate triangulation](../mixed/one/README.md) cannot occur. Here $e$ is the edge of $T$ missing from $H$. There is no assertion that any row can be realized.

The [subsequent refinement](../residual/README.md) reduces this to 25,284 positions on 1,550 triangulations with at most one four. The present stage supplies the input to that refinement.

The following price identity is more general. It works for any $L$ when $H$ has no pentagon. Indeed [the polygon argument](../incidence/GEOMETRY.md) makes the deleted edges a matching of the dual graph. Consequently each exceptional triangle has precisely one long side. A pentagonal face would have a triangle with two long sides, outside this calculation.

## A correction for each missing contact

Use the [three labels and 165 face prices](../sieve/README.md) from [the short table](../sieve/short900.json). Its spline multipliers vanish. Write $H_*(r)$ for the Legendre sum and $g(r)=(1/r-H_*(r))/2$. At side $r$ use the old signed transfer $W_{ij}(r)$, including its sign, when the corner label is $i$ and the label across the side is $j$.

Consider the two triangles on a long edge of length $r$. Its endpoint labels are $b,c$ and the opposite labels are $a,o$. Index [change.json](change.json) by the unordered pair of opposite labels first, then the unordered endpoint pair, both in lexicographic order with repetitions. Each row has seven integers scaled by $10^{10}$. The first and second triples give quadratic Bernstein coefficients of $\mu$ and $\psi$ on $[.90,1.092]$, respectively. The final entry represents $K$. We require $\mu\ge0$, and $\psi=0$ if $a=o$.

On the triangle with opposite label $a$, let the remaining sides $x,y$ be opposite $b,c$, with exterior labels $i,j$. Let $P$ denote the ordinary price of the sorted triple $(3a+o,3b+i,3c+j)$. Use the following inequality in place of its short-domain test.

$$
\begin{aligned}
 &g(r)+g(x)+g(y)-\lambda_a\alpha_a-\lambda_b\alpha_b-\lambda_c\alpha_c\\
 &\qquad-W_{bi}(x)-W_{cj}(y)
 -\mu(r)\frac{x^2+y^2-r^2}{xy}
 -\operatorname{sgn}(o-a)\psi(r)>P+K .
\end{aligned}
$$

The old transfer on $r$ has been replaced on both sides. The $\psi$ terms cancel, just as the old transfers do on short edges. The subtracted cosine terms have nonnegative sum by [the signed turn lemma](../incidence/BOXES.md) for supporting triangles, including ties. Thus for **any** assignment of the three colors we have

$$
 E>B+\sum_v V_v +\sum_{f\subset T}P_f+\sum_{e\in T\setminus H}2K_e.
$$

Here all terms are in energy units. The first three terms are exactly the old scores, including the prices of exceptional faces. The worst change per long edge is $-0.0141106122$. The best is $+0.0721936886$. This reduction needs just 36 corrections, irrespective of how many contacts are missing.

## Validation

[check.py](check.py) uses the [same dyadic interpolation](../incidence/BOXES.md) on $[.90,1.092]\times[.562,.90]^2$. The [cofacial bound](../long/README.md) allows discarding boxes starting at $r\ge1.078$. The other two sides can be ordered when $b=c$ because all exterior labels are included. Both orders of the opposite labels are tested. At each corner maximize the sum of the two short transfers and the old price over all nine choices of $i,j$. Each individual inequality has a common interpolation bound, so the worst corner value suffices. There are 54 oriented classes and [521,525 accepted leaves](../logs/diagonal.txt).

The univariate test proves $g''<12$. Add the maximum absolute second derivative of the short cubic transfers, the absolute second derivative of $\psi$, the larger of the two signed-turn derivative bounds and the weighted angular bound. All scales are converted to units of $10^{-13}$. Round transfers upward and half-residuals downward. The angle weights are nonpositive and the angle enclosures use Arb. [fit.py](fit.py) and [pilot.py](pilot.py) are optional numerical searches.

## The finite list for one deleted contact

* The [wide catalogue](../pending/distinct.xz) covers $n_4\le1$. An eight needs at least two long spokes, so 22,665 rows need inspection.
* With at least two fours, the [marked stars](../profiles87/README.md) and [link estimates](../profiles87/LINK.md) leave only $2\le n_4\le4$, $0\le n_7\le3$. [initial.py](initial.py) regenerates the [two-ring disks](../disk/README.md) with the table base reduced by the worst debit. A positive score after this adjustment excludes all 78 choices at once. There are 6,849 remaining records, or 1,636 after comparison of complete relabelled adjacency lists.
* [edges.cpp](edges.cpp) enumerates all 78 positions per row and reconstructs faces from the two common neighbors of every edge. It tries label assignments first for many positions together, then locally for an individual position. Each positive decision recomputes the original score and the actual correction from the labels. The original signed integer bounds apply with one more summand of magnitude at most $2^{40}$. A failed trial always retains the position.
* [filter.py](filter.py) drops only the further rows proved impossible by the [one-edge comparison in graph 221](../mixed/one/README.md), matching by full adjacency. The [counts](../logs/marked.txt) go from 1,895,478 placements to 70,094 after pricing and then 70,016. There are 14 remaining degree profiles. A marked edge specifies which diagonal actually belongs to the hull triangulation. We keep that information even when two deletions would give isomorphic contact graphs.

Decompress [remaining.xz](remaining.xz) with xz. Each line contains 28 comma-separated adjacency lists, then three decimal masks. Characters have the same zero-based encoding as [the parent words](../pending/README.md). List all unordered edges as $(i,j)$, $i<j$, in lexicographic order starting at zero. The low bit in each mask corresponds to edge 0, 32 or 64 respectively. Set bits designate all positions still to check. Adjacencies from the disk stage are sorted, so no cyclic order should be inferred.

## Replay

After [the global geometry](../frontier/README.md), use these commands from the reference directory with assertions enabled.

~~~sh
python -B long/prove.py
python -B sieve/run.py --broad --jobs 3
python -B profiles87/wide.py
python -B profiles87/one.py
python -B mixed/one/longproof.py
python -B mixed/one/finish.py 3
python -B collar/verify.py --marked
python -B diagonal/run.py 3
~~~

The last command checks the old table and the corrections, regenerates the disk and position lists and compares the entire decompressed result. The earlier conditional theorem at 78 contacts plus this computation leaves a finite one-quadrilateral problem. Neither this census nor its recorded counts settle that problem.
