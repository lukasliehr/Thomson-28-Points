# One deleted contact in the candidate triangulation

**Theorem.** Let $Y$ be a stationary configuration of 28 distinct unit vectors with unordered Coulomb energy $E(Y)\le E(X)$, where $X$ is the [certified tetrahedral candidate](../../local/README.md). Suppose a triangulation $T$ of the actual convex hull is in [row 221](../../maps/h6.txt), after a permitted relabeling. Exactly one of its 78 edges having chord greater than 0.90 is impossible. Together with [the case of no such edge](../README.md), this forces at least two such edges in any noncongruent competitor of this graph class.

The proof needs the chosen triangulation to be a hull triangulation, since it uses support and a signed turn on the marked diagonal. The existence of a combinatorial completion to this graph class alone is insufficient.

Assume that exactly one edge $e$ exceeds 0.90. The first step shows that $e$ is in orbit 6 and its length is below 1.00. The [second step](#the-remaining-orbit-with-the-marked-edge-transported-first) proves that the relabeled configuration must be inside the marked local comparison region. It follows that $Y$ would be congruent to $X$, contradicting the missing contact.

Use [longproof.py](longproof.py) with [long.npz](long.npz) to verify this first step. Run `python -B mixed/one/longproof.py` from the reference directory. The [recorded run](long.txt) gives the individual bounds.

## Geometry

The [support and exposure certificates](../../caps/README.md) give the lower separation .562, support height above .838 and hull edge upper bound 1.092. All contacts of chord at most .90 are strictly exposed edges. Thus the contact graph is exactly $H=T-e$. In particular the 300 pairs outside $T$ are nonedges of chord greater than .903. With no common contact the lower bound is 1.14. With exactly one common contact the bound is .97 by the [crossing test](../../caps/CROSSING.md). Indeed a crossing of any short edge would give two common contacts. Without such a crossing, a nonedge lies in a face of $H$, as no shorter arc of chord at most .97 contains a vertex. There is only one quadrilateral, and both its diagonal pairs have two common contacts. The interval upper bounds for nonedge chords use Cauchy–Schwarz as in the [angular verifier](../../maps/README.md), using common neighbors in $H$. This is important even for pairs which themselves do not touch the exceptional faces.

The permutations from [masks.py](../masks.py) are checked against the entire edge set of $T$, and the seven orbits of the representatives are checked to partition that set. A representative may consequently be fixed without imposing any symmetry on $Y$. The joint angular bound on the actual triangulation is valid because these are hull triangles. In particular it is unnecessary to flip a quadrilateral or to infer that a new diagonal gives a supporting plane.

| Orbit | Representative in candidate numbering | Tested interval for the long chord | Number of certificates | Verified surplus over 310.491543 exceeds |
|---|---|---|---|---:|
| 0 | (3,27) | [.90,1.092] | 1 | .06727 |
| 1 | (26,27) | [.90,1.092] | 1 | .04076 |
| 2 | (4,27) | [.90,1.092] | 1 | .03003 |
| 3 | (4,20) | [.90,1.092] | 1 | .00320 |
| 4 | (4,23) | [.90,1.092] | 1 | .00300 |
| 5 | (4,11) | [.90,1.092] | 4 | .00452 |
| 6 | (3,4) | [1.00,1.092] | 1 | .00223 |

For orbit 5 split both $(3,4)$ and $(2,11)$ at .815 and check all four closed boxes. For orbit 6 add the two signed turn terms below. All other tests in this table use zero turn charge.

## Checking the exceptional faces

[The angular calculation](../../maps/README.md) still prices 50 faces on ordinary intervals. [longproof.py](longproof.py) intercepts the two face evaluations at the marked edge, using the same ordered list of triangles, shared terms, angular weights and transfers. Their long-edge univariate terms, each with its own transfer sign, are tabulated separately on the correct chord interval at 2049 grid points. These evaluations use exact rationals rounded down to scale $2^{28}$.

Write $L$ for the long chord, $u,v$ for the two short chords and $D$ for the absolute determinant of the three vectors. With support height $h$ the plane circumradius is $R=\sqrt{1-h^2}$. Twice the Euclidean area is $Luv/(2R)$, so $D=hLuv/(2R)>0.21$. This uses $h>.838$, $R<.546$, $L\ge.90$, and $u,v\ge.56$. With $t_i=1-r_i^2/2$ for the edge chords, set $H=.838^2$. The support condition implies
$$
D^2=1+2t_0t_1t_2-\sum_i t_i^2,\qquad
(1-H)D^2\ge 2H\prod_i(1-t_i).
$$
[longface.cpp](longface.cpp) rounds the product intervals outwards at scale $2^{18}$. All products are positive. The lower estimate uses three lower endpoints and subtracts the three upper squares to enclose $D^2$ from below, and conversely from above. Discard boxes forced below .21 in determinant or violating the support condition. A retained box needs $D\ge.18$ before interpolation. Split if necessary. A box proved to satisfy this determinant bound and the support inequality need not repeat those tests on its descendants.

For either marked face the optional correction is
$$
-\kappa(L-.89)\frac{u^2+v^2-L^2}{2uv}.
$$
The fraction is the cosine of the opposite Euclidean angle. These two cosines across an actual hull edge sum to a nonnegative number, including a flat diagonal, by [the signed turn lemma](../../incidence/BOXES.md). Both multipliers coincide and are nonnegative. Hence the correction can only decrease the total. The final row of the table uses $\kappa=1$.

The curvature calculation in [longproof.py](longproof.py) uses the weighted angular estimate from the ordinary proof on the enlarged box with $D\ge.18$. The long univariate term has second derivative below 20 by an exact Bernstein test. For $0\le\kappa\le2$, the pure second derivative of the correction in $L$ has magnitude at most $2(3\cdot1.092-.89)/.56^2<20$. In either of the other variables it has magnitude at most $2(1.092-.89)1.092^2/.56^4<20$. A total ceiling of 200 suffices. Subtract the interpolation loss using the largest possible grid spacing $.34/2048$ on all three axes. Trial corners only influence when to stop subdividing.

In the integer kernel the grid denominator for each $t_i$ is $2\cdot10^6\cdot2048^2$. Its product with $2^{18}$ fits signed 64 bits. The determinant estimates, before comparing to rational constants, use products of three numbers bounded by $2^{18}$. The final comparisons use signed 128 bits. The turn multiplier is represented in quarters. At the grid points the correction numerator is bounded by $8\cdot2^{19}\cdot 2^{44}\cdot2^{56}$, fitting signed 128 bits. Division rounds toward zero, followed by a one-unit deduction for a negative numerator. The correction magnitude is below $2\cdot(1.092-.89)\cdot(2\cdot.90^2+1.092^2)/(2\cdot.56^2)<2$ before scaling. Interpolation subtracts less than 9 before scaling. With the ordinary bound 36 on the other terms, signed 64 bits suffice at scale $2^{56}$.

## The remaining orbit, with the marked edge transported first

The [marked local comparison](../../collar/README.md) uses candidate numbering. Its four allowed exceptional edges are $(0,9),(1,8),(2,11),(3,10)$. We require only one of these. In [finish.py](finish.py), the checker maps column 295 of the upper-triangular pair table for catalogue row 221 to $(0,9)$. It verifies that images of $(0,9)$ under the supplied graph automorphisms exhaust all twelve edges of orbit 6. Consequently we may use the inverse of such an automorphism to give the actual long edge this label.

This relabeling takes place **before** computing $G_X$. Every ensuing Gram bound uses $(0,9)$ as the long edge in the resulting labelling. No invariance of a Gram bound under an arbitrary graph automorphism is required.

The new marked domain is $[.90,1.00]$. The other eleven positions in the last orbit are, in mask order,

$$
(4,3),(11,2),(3,10),(3,13),(14,0),(2,12),
(2,5),(7,0),(15,1),(8,1),(6,1).
$$

A 0 in a mask requires chord in $[.56,.815]$, a 1 requires $[.815,.90]$, and x permits either. The split is exactly grid point 1536. The verifier expands every mask and takes the union, which must be the full set of 2048 assignments. The archive has 48 masks with four x positions, 147 with three and 26 with two. These account for $48\cdot16+147\cdot8+26\cdot4=2048$ assignments. All 66 remaining ordinary edges use $[.56,.90]$ without subdivision.

Use the same signed turn at $(0,9)$ with $\kappa=1/4$. For each mask bound $E-U-0.01G_\tau$ as in the [regular graph proof](../README.md), keeping the two exceptional face domains and correcting the special univariate terms by the same Gram coefficients that apply to every other edge. Here $\tau$ encloses the candidate dots in this fixed numbering. The verifier converts a certified lower bound $M$ into $G_X\le-100M+10^{-7}$. It requires this upper bound to be strictly below 2.30. In the [recorded verification](rest.txt) the largest upper bound was 2.265069 rounded up. This step checked 221 patterns in 255.151 seconds on Worldstream with two workers.

The marked local theorem uses common neighbors in the reference graph $T$. Counting common neighbors in $H$ can only decrease their number, which preserves or raises every nonedge lower bound. The checker verifies this count comparison pair by pair. The long edge cap 1.00 is within the allowed 1.092. The other three potentially long edges of the local theorem are short here. Global separation supplies the required .562 for the local proof even though the graph intervals were enlarged to start at .56. The marked local theorem therefore applies after the verified transport. The actual candidate has 78 chords shorter than .814. All 78 are exposed and any triangulation already contains them, so a congruent configuration cannot have this marked contact missing.

Run `python -B mixed/one/finish.py 2` and `python -B collar/verify.py --marked` along with the first step and its stated geometric prerequisites. The graph verifier accepts one to three workers, using Linux fork for multiple workers. It reads [rest.npz](rest.npz) without any numerical fitting. For an optional numerical refinement of a leaf run `python -B mixed/one/discover.py 0` with SciPy installed. This writes a fresh proposal below the local temporary directory. The floating-point score is only a search diagnostic.

### Archive and numerical search

The [graph archive](rest.npz) is a NumPy archive using standard ZIP LZMA compression. The uncompressed arrays are identical in dtype, shape and every byte to the arrays used for the replay. This was checked after compression. [The array fingerprints](archive.txt) record the SHA-256 digests in row-major order.

For discovery, label the eleven available positions starting at zero. First split positions $0,1,2,3,5,8,10$ in every possible way, initially leaving four positions free. Fit a new dual for each partial assignment. For a numerical Gram bound above 2.219 try splitting position 6 and inherit the parent's solution as the starting point. Repeat with position 9 for the remaining difficult assignments. The output masks and factors alone suffice for the verifier. These numerical limits control search cost only.
