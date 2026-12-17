# Closing the three remaining mixed graphs through 0.90

Let $Y$ be a stationary configuration of unordered energy $E(Y)\le E(X)$, where $X$ is the [certified tetrahedral candidate](../local/README.md). Select a triangulation of the convex hull with every edge, including the added diagonals, of chord at most 0.90 and with at most one vertex of degree four.

The [sieve](../sieve/README.md) and its [complete replay](../logs/angular.txt) leave three adjacency classes outside degrees five and six. [replay_mixed.py](replay_mixed.py) eliminates all three by a further fit on exactly the same domains. It reads the zero-based lines of [left900.txt](../pending/left900.txt), compares the complete strings with their counterpart in the old final witnesses, and runs [the angular verifier](../maps/fast.py) on the new integer arrays in [mixed.npz](mixed.npz). The cap, separation, exposure and crossing inputs are the ones used for the last eight classes in [last.py](../sieve/last.py). In particular, the lower chord bound on a nonedge with no common neighbors is 1.14, with one common neighbor 0.97, and otherwise 0.903.

| Class | Exceptional vertex and degree | Lower-bound surplus over 310.491543 exceeds |
|---|---|---|
| 19 | 16, degree 7 | 0.020711 |
| 22 | 7, degree 7 | 0.017243 |
| 205 | 27, degree 4 | 0.018288 |

Consequently the only possible graphs under the stated assumptions are rows 40 and 221 of the [separate catalogue](../maps/h6.txt), as shown by the [degree-five-and-six proof](../maps/README.md).

Run `python -B mixed/replay_mixed.py` from the reference directory. [The recorded run](mixed.txt) took 24.277 seconds on Worldstream. The fixed factors have 24 positive Legendre degrees and 27 rows per degree. The scalar minima use 136 chord pieces, and the face tolerance is three millionths. The tolerance only affects subdivision. Every accepted inequality uses a proved lower bound on each box.

The numerical improvement came from returning to a coarse grid before refining the old witnesses, giving the angular multipliers room to change. The new schedule starts with six nodes on an edge, 60 on a nonedge, and a smoothing parameter of $8\cdot10^{-5}$. The final optimization uses 42 and 840 nodes, respectively. Neither numerical stage is used by the verifier.

## Excluding regular row 40

For the only other regular graph, the [row 40 verification](check40.py) establishes $E>310.491543$. No additional local comparison is needed. Together with the preceding checks and their prerequisites, **only regular row 221 remains when the maximum edge is at most 0.90 and there is at most one vertex of degree four**.

The proof uses the same strengthened pair intervals and the same angular checker. The original domain is covered by a binary subdivision into 61 boxes. Every internal vertex chooses one edge of the graph and splits its chord at 0.815, i.e. at grid index $1536$ of $2048$ on the interval $[0.56,0.90]$. Both children contain the split point. Thus there are no assumptions about strict inequalities, rotational symmetry or the order of the lengths. For each string in [forty.npz](forty.npz), an entry $s$ specifies the zero-based upper-triangular pair index $|s|-1$. A negative value selects the lower interval and a positive value the higher one. [check40.py](check40.py) checks that the specified pairs are edges without repetition, then recursively requires both children of every split, with no gaps or duplicate leaves.

The successive splitting edges along a deepest branch, in [row 40](../maps/h6.txt) numbering, are
$$
(23,27),(10,11),(15,23),(18,26),(9,18),
(13,23),(4,11),(1,7),(0,2),(16,18).
$$
The first four cuts are common to every branch. Later cuts depend on whether a single inequality can already exclude a prefix. Each terminal box has its own factors, signed angular multipliers and shared-edge transfers. The smallest certified surplus exceeds 0.0004826. [The recorded run](forty.txt) took 99.404 seconds with one worker.

Run `python -B mixed/check40.py` from the reference directory. Append `3` for the optional three-worker Linux replay. The code only calls the existing angular verifier with different input arrays and edge windows.

## Closing regular row 221

**Conditional conclusion.** If the hypotheses of this note hold, including at most one degree-four vertex and maximum triangulation chord at most 0.90, then $Y$ is congruent to $X$ after relabelling. The graph-specific calculation here gives $G_X<2.384$. The [local comparison on the 0.90 graph](../collar/verify.py) supplies strict growth through $G_X=2.48$ for separated stationary competitors. This conclusion requires that local comparison, the geometry and preceding graph coverage in addition to the three replays in this folder.

Use the permutation for row 221 in [maps/replay.py](../maps/replay.py). In candidate numbering, take the following twelve edges, in this order.

$$
(4,3),(11,2),(3,10),(3,13),(14,0),(2,12),
(2,5),(7,0),(0,9),(15,1),(8,1),(6,1).
$$

For each edge assign bit 0 if its chord is at most 0.830, bit 1 if it is at least 0.830, with either choice at equality. All other 66 edges retain the whole $[0.56,0.90]$ interval. In the 59 [supplied patterns](regular.npz), an x allows either bit. The numerical fit used symmetry and a greedy cover of binary masks. The proof checks full coverage directly.

[check221.py](check221.py) transports the regular graph to candidate numbering and checks all edges, including each of the twelve selected ones. Every permutation supplied by [masks.py](masks.py) is tested on this entire graph, along with its induced permutation $q$ of the twelve positions. For a pattern $p$, the verifier lists all assignments satisfying the conditions $p_{q(k)}$ at the original position $k$. Their union is checked against all 4096 words. Thus every labelled $Y$ has a relabelling to which one of these 59 angle certificates applies. The local comparison uses this very relabelling. No symmetry of $Y$ is assumed.

In the 2048-interval grids, the upper endpoint of a low window uses $\lceil2048\cdot270/340\rceil$, and the lower endpoint of a high window uses the floor. The windows are closed and overlap. Every pattern has a separate bound $M$ on $E-U-\mu G_\tau$ with $U=310.491543$, $\mu=0.011$ or $0.012$, and $|G_X-G_\tau|<10^{-7}$ as in the [face proof](../maps/README.md). Hence $G_X\le -M/\mu+10^{-7}$ for a competitor. The checker compares this bound to 2.468 by rigorous interval arithmetic. The largest reported upper bound is 2.383546 rounded up.

Run `python -B mixed/check221.py 2` from the reference directory. [The recorded run](regular.txt) used two workers and took 59.893 seconds. The worker count defaults to one. All three replays use NumPy, python-flint and the existing C++ face kernel. No numerical fitting is used at verification time.
