# Excluding the last 165 assignments

**Claim.** None of the assignments in [boxes.txt](../finish/boxes.txt) can occur at energy at most $E(X)$ under the geometric conditions of the preceding reduction. Here $X$ is the [certified equilibrium](../local/README.md), and $U=310.491543>E(X)$.

The [integer witnesses](spline.npz) have one entry per data line, in file order. The [checker](check.py) proves a lower bound on $10^9(E-U)$, rounded down, on the full continuous domain of each assignment. The [smallest result](scores.txt) is 7,413. There is no further subdivision of the list of assignments.

| Row | Long edges in candidate labels | Tests | Least lower bound for $E-U$ |
|---:|---|---:|---:|
| 0 | $(0,7),(1,15)$ | 127 | 0.000008566 |
| 1 | $(0,7),(3,4)$ | 25 | 0.000007413 |
| 2 | $(0,7),(1,15),(2,11)$ | 13 | 0.000029529 |

The new freedom is to choose **two different kinds of piecewise affine functions**. The first transfers a contribution between the two triangles incident to an edge. The second weights the signed turn across a long diagonal. The functions of each kind are shared across the edge, with the respective signs described below. Each has only nine ordinates. This allows different behaviour close to the $.90$ threshold and further along the long-edge interval, and leaves a simple interpolation bound.

## Domain and indexing

Use $T$ for the triangulation of the actual convex hull and $H$ for all chords through $.90$. The [preceding calculation](../finish/README.md) reduces every possible noncongruent stationary competitor to one of the three rows and then to a representative interval assignment for that row. In all three rows $T$ is [hull 1235](../residual/hulls.xz) and is identified with the candidate triangulation. The missing contacts $M=E(T)\setminus E(H)$ have no common incident triangle. Angles around a vertex in the radial projection of $T$ sum to $2\pi$.

The witness arrays use the original hull labels. [check.py](check.py) independently converts the twelve column headings from candidate labels using the full [permutation](../transport.txt). It checks that all twelve pairs are distinct edges of $T$ and that the M columns give exactly the marks in [remaining.txt](../remaining.txt). It uses the interval $[.90,1.078]$ for M, $[.56,.815]$ for 0, $[.815,.90]$ for 1 and $[.56,.90]$ for the 66 other edges. These are closed enlargements. The value in the input bound column is never used to pay for any part of the proof.

## Lower bound on the energy

Write $r_{ij}=|y_i-y_j|$ and $t_{ij}=1-r_{ij}^2/2$. For degrees $1\le l\le24$, let $Z_l=F_l^\top F_l$ with $F_l$ the real matrix represented by the integer factors. Define
$$
 \psi_{ij}(r)=\frac1r-2\sum_l (Z_l)_{ij}P_l(1-r^2/2).
$$
The addition theorem for Legendre polynomials gives $[P_l(t_{ij})]\succeq0$, with diagonal one. Its inner product with $Z_l$ is nonnegative. Subtract these nonnegative quantities from the energy to get a constant $-\sum_l\operatorname{tr}Z_l$ and the sum of the 378 residuals $\psi_{ij}$.

For each of the 300 pairs outside $T$, use the [nonedge intervals](../matching/POSITIONS.md#two-quadrilaterals) obtained by counting common neighbours in **the actual $H$**. The proof works with any number of quadrilaterals and no pentagon. With $k$ the count truncated to three, the lower chord limits for $k=0,1,2,3$ are $1.16,.97,.903,.903$. The lower limit for the product is $-1$ if $k=0$, otherwise $2ka^2/(1+(k-1)b)-1$ with $a=1-.90^2/2$, $b=1-.562^2/2$. Denote the sum of these 300 minima by $N$.

For an edge $e$ and either incident face $f$, let $s_{fe}$ be $+1$ on its first incident triangle in lexicographic order and $-1$ on the other. Put $v=r-.725$. Choose the transfer
$$
 Q_e(r)=B_{0e}v+6B_{1e}v^2+A_e(r),
$$
using a separate pair of polynomial coefficients for marked edges. The values of $A_e$ at the nine equally spaced knots of the **full side interval** determine it by linear interpolation. The full interval means $[.56,.90]$ for an ordinary side even when it has a low or high cut, and $[.90,1.078]$ for a marked side. The two values $s_{fe}Q_e(r_e)$ sum to zero at the same chord $r_e$.

For a marked side of length $L$, with other chords $x,y$ in its triangle, set
$$
 c_f=\frac{x^2+y^2-L^2}{2xy}.
$$
By the [signed turn lemma](../incidence/BOXES.md#the-signed-turn-at-a-hull-edge), the sum of these two Euclidean cosines across the marked side is nonnegative. Let $w_e$ be another interpolant on the same nine knots, with nonnegative ordinates. Subtract $w_e(L)c_f$ on **both** incident faces. Their total correction is nonpositive, including at a flat edge. The knot values of $A_e$ can have either sign.

Let $h_i$ be vertex weights and $\alpha_{fi}$ the spherical angles. Use
$$
 C_f=\min\left\{
   \sum_{e\subset f}\big(\tfrac12\psi_e(r_e)+s_{fe}Q_e(r_e)\big)
   -\sum_{i\in f} h_i\alpha_{fi}
   -\sum_{e\in M\cap f} w_e(r_e)c_f
 \right\}.
$$
The last sum is either absent or a single term. Minimize over the three side intervals, with the [necessary supporting-plane restrictions](../mixed/one/README.md#checking-the-exceptional-faces) on marked triangles. There are exactly 52 face contributions, including two marked ones per missing contact. Cancellation of the transfers and angle terms gives
$$
 E-U\ \ge\ -U-\sum_l\operatorname{tr}Z_l+N+
       2\pi\sum_i h_i+\sum_f C_f .
$$
The same inequality holds after replacing all minima by certified lower bounds. No local Gram-distance hypothesis or symmetry of the competing points is needed in this step.

## Verifying the piecewise affine terms

The [existing verifier](../matching/README.md#interval-arithmetic) supplies the angular, support, nonedge and polynomial bounds. The following additions are used only for the piecewise affine mode of [kernel.py](../matching/kernel.py) and [fast.cpp](../matching/fast.cpp).

* Factors are in units $2^{-21}$. The vertex weights, polynomial coefficients, signed transfer ordinates and turn ordinates are in units $1/S$ with $S=2^{28}$. Their respective array names are F, h, B, extra and turn. Pair columns are in upper-triangular lexicographic order. The checker verifies $|A_e|\le1$ and $0\le w_e\le1/4$ at every knot. Linear interpolation preserves both restrictions.
* The 2,048 grid steps place all knots at multiples of 256. Every larger cube is subdivided unless proved infeasible. A dyadic cube of at most 256 steps lies in one knot interval on each axis. A corner at a knot gives the same value from either side. The signed transfer is affine there and adds no pure curvature. At node $256j+k$ use the signed integer combination of ordinates with weights $256-k,k$, divide by 256 and floor after applying the sign. At node 2048 use $j=7,k=256$. The two rounded values need not cancel, since they are separately below the exact values that cancel.
* Write $D$ for the largest absolute difference of successive integer turn ordinates. The slope magnitude is bounded by $m=\lceil8000D/(178S)\rceil\le12$. On each segment, differentiating $-w_e(L)c_f$ twice in $L$ gives $(2Lw'_e+w_e)/(xy)$. Its absolute value is at most $(2\cdot1.078m+.25)/.56^2$. The absolute pure second derivatives in $x,y$ are bounded by $.25\cdot1.078^2/.56^4<3$. The code takes the larger of these bounds, rounded upward in tenths, and adds it to every axis of the marked face.
* In grid units let $a,b,c$ be $L,x,y$ multiplied by $1000\cdot2048$, and $q$ the integer interpolation numerator for $w_e$, so $w_e=q/(256S)$. The turn term at scale $S^2$ is rounded down by signed division of $-q(b^2+c^2-a^2)S$ by $512bc$. Since $q\le64S$ and $a,b,c<2^{22}$ the numerator has magnitude below $2^{109}$. The denominators are positive. The signed transfer interpolation numerator has magnitude at most $256S$. Grid values are checked before and after the transfer. With all three univariate contributions bounded by 8 each, the three angle contributions by $\pi$ each and the new cosine correction by 2, the absolute point cost is less than $36S^2$. The same checked curvature ceiling of 20,000 tenths per coordinate and the original signed 128-bit interpolation arithmetic suffice. In this mode a terminal interpolation cube has at most 256 steps, so the loss is less than $2S^2$. All resulting point and lower values fit signed 64 bits.
* The interpolation deduction for pure second derivative upper bounds $K_i$ and side widths $d_i$ is $\sum_i K_i d_i^2/8$. Repeated one-variable interpolation proves this bound without mixed derivatives. Trial point values and tolerances determine only whether to subdivide. A decision to stop still returns the least corner lower bound minus the full deduction. The nonedge calculation uses 230 Bernstein subintervals. The final integer is the floor of a lower Arb endpoint on $10^9(E-U)$.

## Replay

From the reference directory, with the pinned [dependencies](../requirements.txt), run

~~~sh
python -B closure/check.py 9
~~~

This [standalone last step](replay.txt) assumes the preceding geometric and assignment reductions. It reads fixed integer witnesses and does no fitting. The [ledger](scores.txt) uses zero-based assignment numbers, omitting the input header. The full proof command also regenerates and checks the input list. The optimization that suggested the witnesses used smooth minima on progressively finer grids and L-BFGS. Orthogonalizing, sparsifying and rounding the factor rows reduces the file size. Only the resulting integer arrays enter the verification.

## Optional numerical experiment

[refit.py](refit.py) implements the sampled objective and its analytic gradient in NumPy and SciPy. It starts at the decoded certificate for a specified data line. It is an illustration of the method, with a different search schedule from the original discovery. For example, from a checkout with the search dependencies installed run

~~~sh
OPENBLAS_NUM_THREADS=1 python -B closure/refit.py 11 --nodes 17 --steps 10 --replay
~~~

For values $v_i$ on a sample grid it uses $-t\log\sum_i\exp(-v_i/t)$ in place of each minimum, with $t>0$. Its derivatives are weighted averages with weights proportional to $\exp(-v_i/t)$. At the knots of the turn weight the search enforces the interval $[0,1/4]$. It minimizes the negative of the resulting sampled lower estimate. The optional replay rounds the initial and refitted arrays separately and evaluates the rigorous bounds. An improvement on the grid can weaken the continuous certificate. The experiment never writes the proof archive.
