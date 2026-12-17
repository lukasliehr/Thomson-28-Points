# Five hulls for three or more quadrilaterals

Use the hypotheses and geometric inputs of [the matching proof](../matching/README.md). Let $Y$ be stationary with unordered Coulomb energy $E(Y)\le E(X)<U=310.491543$. Suppose the graph of all chords through $.90$ has $L\ge3$ quadrilaterals, no pentagon and otherwise only triangular faces. Let $T$ be any triangulation of the actual convex hull.

**Theorem.** Every vertex of $T$ has degree five or six. Only the following five labelled graph representatives are needed, without imposing any further upper bound on the longest hull edge.

| [Hull row](../residual/hulls.xz) | [Regular map](../maps/h6.txt) | Counts retained | Lower bound on $10^9(E-U)$ over those counts |
|---:|---:|---:|---:|
| 365 | 37 | 3–9 | −16,308,991 |
| 370 | 40 | 3–9 | −30,010,940 |
| 870 | 152 | 3–9 | −21,499,340 |
| 1235 | 221 | 3–9 | −44,334,700 |
| 1352 | 264 | 3–9 | −15,510,517 |

Both catalogues are indexed from zero. The adjacency words agree directly in these labellings. These are precisely the five maps left in the [earlier regular calculation](../maps/README.md) at maximum chord $.92$. Here the 35 graph/count pairs in [remaining.txt](remaining.txt) give $E\ge310.447208300$ in the stated branch. They are necessary cases and carry no assertion of realizability.

## Counting the cases

Start with all rows of [allowed.xz](../matching/allowed.xz) at $L\ge3$. The [preceding calculation](../matching/POSITIONS.md) gives, separately for each $L$, a necessary pairwise compatibility relation on the 78 potential long edges. Each actual choice is a clique of size $L$ in that relation. The corresponding dual edges form a matching. The input has 881 hull/count pairs on 181 hulls, including 590 pairs on 128 hulls with at least one four or seven.

| Check | Hull/count pairs excluded | Pairs remaining | Hulls remaining |
|---|---:|---:|---:|
| [One simultaneous inequality per hull](roots.txt) | 766 | 115 | 17 |
| [26 further inequalities on eight hulls](mixed.npz) | 52 | 63 | 9 |
| [112 further inequalities on four regular hulls](regular.npz) | 28 | 35 | 5 |

The first archive handles the eight remaining hulls with a four or a seven using at most three splits on any path. On hull 366, for example, first separate edge 27 into a low short, high short or long side. A low short side needs only one inequality. A high short side uses both statuses of edge 70, short or long. If edge 27 is long, use the three-way split at edge 70. Its low short case needs one inequality, and each other case splits edge 8 into short or long. This gives eight leaves, each handling every admissible completion and deletion count within its cell.

The regular hulls 1064, 1814, 47 and 533 use 3, 5, 22 and 82 leaves respectively. On the last hull the longest path tests 12 distinct edges.

## Domains and coverage

[domain.py](domain.py) enumerates unordered edges in lexicographic order from zero. These are indices among the **78 edges** of $T$. A path in either witness archive starts with its hull number and then contains pairs of integers $(e,s)$. Padding is $(-1,0)$. The status defines a closed domain for boundary estimates.

| $s$ | Required status of edge $e$ | Chord interval |
|---:|---|---|
| 0 | short | $[.56,.90]$ |
| −1 | low short | $[.56,.815]$ |
| 1 | high short | $[.815,.90]$ |
| 3 | long | $[.90,1.078]$ |

The coverage test requires a common next edge at each internal node. It tests both children $\{0,3\}$ or all three $\{-1,1,3\}$. A cut never repeats an edge in one path. The short-edge grid point 1536 of 2048 is exactly $.815$. Actual long edges are strictly longer than $.90$, so the shared boundary points preserve coverage.

Write $R$ for the forced long edges, $S$ for the forced short edges and $k=L-|R|$. Discard the count if $k<0$ or $R$ contains a forbidden pair. For $k=0$ use the empty extension. Otherwise start with the edges outside $S$ compatible with every member of $R$ and having at least one compatible partner. There are no loops, so this also excludes $R$ when it is nonempty. Every additional chosen edge must have at least $k-1$ partners in this list. Repeatedly remove edges failing that test. Inductively the $k$ edges of every valid extension remain. If the surviving list $A_L$ has fewer than $k$ entries, the cell cannot contain that count. A missing child is permitted only when all counts there are impossible by this calculation.

## One price for the whole cell

[lower.py](lower.py) uses the [matching decomposition](../matching/README.md#the-replacement-formula) with two graphs sandwiching the possible contact graph $H$. Set
$$
 H_- = T\setminus\left(R\cup\bigcup_L A_L\right),\qquad H_+=T\setminus R .
$$
For each of the 300 pairs outside $T$, count common neighbors in $T,H_-,H_+$, truncating respectively at three, three and two. Call the results $u,v,w$. Put $a=1-1.078^2/2$, $c=1-.90^2/2$, $b=1-.562^2/2$. By Cauchy–Schwarz the inner product is at least
$$
 \max\{B(u,a),B(v,c)\},\qquad B(j,x)=\frac{2jx^2}{1+(j-1)b}-1.
$$
For $j=0$ this gives $-1$. The upper endpoint is $1-r_w^2/2$ with $(r_0,r_1,r_2)=(1.16,.97,.903)$, since $H\subseteq H_+$ and the [no-pentagon nonedge bounds](../matching/README.md#changing-the-nonedge-intervals) apply. This accounts for a forced deletion even when it touches neither exceptional triangle under consideration.

Use the [single-diagonal Bernstein arithmetic](../single/README.md#checking-all-prices) on these nonedge intervals. Compute the ordinary triangle prices $a_f$ and each relevant replacement $a_{f,e}$ with [the integral matching kernel](../matching/kernel.py). An indicated $.815$ cut applies to the short side in every occurrence, including in the marked price for a different side. Faces with a long side use the support and signed-turn tests. No replacement transfers a supporting-plane test to the other diagonal of a quadrilateral.

Let $C$ be the sum of the base terms including the subtraction of $U$, all nonedge prices and all ordinary face prices. For the two faces on edge $e$, use opposing signs $s_{fe}$ and put
$$
 d_{fe}=a_{f,e}-a_f+s_{fe}J_e-\lambda,\qquad
 d_e=\sum_{f\ni e}d_{fe}.
$$
The constants $J_e$ cancel on every selected edge. Restore $2L\lambda$ at the end. Each selected edge replaces the two previously included ordinary prices exactly, by the matching property. For each fixed $L$ put
$$
 w_f=\min\big(\{0\}\cup\{d_{fe}:e\in A_L,\ f\ni e\}\big).
$$
Writing $s_k$ for the sum of the $k$ smallest listed values, the lower bound is
$$
 E-U\ge C+\sum_{e\in R} d_e+2L\lambda+
 \max\left\{s_k((d_e)_{e\in A_L}),\quad
 \sum_f w_f+s_k\left(\left(d_e-\sum_{f\ni e}w_f\right)_{e\in A_L}\right)\right\}.
$$
Indeed, the sum of nonpositive face prices over the distinct endpoints used by the extension is at least their sum over all faces. Either sorted sum relaxes further compatibility requirements. All terms are rounded down as in [the matching checker](../matching/README.md#interval-arithmetic). The shifted prices and their sums use Python integers in units $2^{-56}$. The comparison tables give floors at scale $10^9$.

[run.py](run.py) checks every row of the first table. For each subsequent archive and each count, take the least certified score over leaves retaining the count. If no such leaf exists the count is impossible. A positive integer score excludes the case. Otherwise retain the strongest verified lower bound. The checker compares the surviving table line for line and separately requires every surviving graph to have no four or seven.

## Replay

After [the matching and pair checks](../matching/POSITIONS.md) keep their work directory. If this directory is `tmp/match`, run from the reference directory on Linux with assertions enabled.

~~~sh
python -B many/run.py tmp/match 7
~~~

The last argument is the number of workers. The [numerical search](schedule.cpp) starts from the matching work directory's `adapt` files. Its longer coarse phases use 6 and 8 nodes per side with up to 720 and 1,080 iterations. The finer phases go through 24 nodes. The accepted bound always comes from a new integer and interval calculation on the continuous domains, independent of how the coefficients were found. Different floating-point proposals may fail the comparisons on a different architecture. This makes the replay inconclusive in that environment.

The first check uses 136 nonedge subintervals. Both additional archives use 190, with the finer face tolerance of one millionth. The angular factors have degree 24 and rank 26. The helper arrays for the additional checks are stored as integers.

The [Worldstream replay](replay.txt) regenerated all 181 initial trials from the matching work directory and verified the archives. The run took about 319 seconds on seven workers, including compilation and table construction. In units of $10^{-9}$ the least positive initial score was 2,927. The two archives gave minimum scores of 28,045 and 61,432.
