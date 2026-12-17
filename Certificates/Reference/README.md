# The Thomson problem for 28 points

**Proposed computer-assisted proof, 17 December 2026.** The tetrahedral equilibrium minimizes the Coulomb energy of 28 unit charges on the unit sphere. Equality determines the configuration up to an orthogonal transformation and a permutation.

## Theorem

Let $Y=(y_0,\ldots,y_{27})$ consist of 28 distinct points of $S^2\subset\mathbb R^3$. Count each unordered pair once. Let $X$ be the [exact equilibrium](local/README.md) specified by the contraction box in [candidate.py](local/candidate.py). Then
$$
 E(Y)=\sum_{0\le i<j<28}\frac1{\|y_i-y_j\|}
 \ \ge\ E(X)=310.49154235820184904127783508071688211016\ldots
$$
with equality if and only if $y_i=O x_{\sigma(i)}$ for some $O\in O(3)$ and $\sigma\in S_{28}$. The equivalence includes reflections. No symmetry of $Y$ is assumed.

The configuration consists of a regular tetrahedron and two 12-point orbits under the tetrahedral rotation group. The [coordinate table](local/candidate.txt) has error below $10^{-125}$ per entry. The [equilibrium check](local/candidate.py) encloses the energy strictly between the rational number
~~~
310.4915423582018490412778350807168821101621712695741929934570716111897230427383299656746852951042844697
~~~
and that number plus $10^{-100}$.

## Proof

The [proof manuscript](PROOF.md) develops the shorter route with a common graph catalogue for all contact counts. The outline here gives the route with separate checks at 77 and 78 contacts. Both use an [independent count of the parent triangulations](parents/README.md).

Compactness and divergence at collisions give a global minimizer. Every minimizer is stationary. It therefore suffices to show that any stationary $Y$ with $E(Y)\le E(X)$ is congruent to $X$. Set $U=310.491543>E(X)$. All numerical exclusions below apply under the geometric conditions established for such a competitor.

**1. Reduce to a marked triangulation.** The [marked-point estimates](caps/README.md) put the origin inside the hull, separate the charges by more than $.562$ and show that chords through $.903$ are strictly exposed edges. Let $H$ be the graph of all chords through $.90$, and triangulate the actual convex hull to get $T$. Then $H\subseteq T$ and $T$ has 78 edges and 52 faces. The [polygon argument](incidence/GEOMETRY.md) and [incidence bounds](incidence/README.md) give
$$
 L=78-|E(H)|=q+2p\le9,\qquad p\le1,
$$
where $q,p$ count contact quadrilaterals and pentagons. All other contact faces are triangles. Every supporting chord is [shorter than 1.078](long/README.md).

**2. Cover the combinatorial possibilities.** [Small separators](separators/README.md), [degree profiles](profiles87/README.md), [two-ring disk enumeration](disk/README.md), [degree-eight exclusion](valence/README.md) and [the final high-degree cases](high/README.md) supply a finite cover independent of a conjectured hull. The full-width catalogue has 4,702 entries before [tightening](high/reduced.xz). The following cases exhaust the possibilities.

| Case | Argument |
|---|---|
| $L=0$ | The [78-contact theorem](frontier/README.md) gives congruence to $X$. It uses a [stationary local comparison](collar/README.md) once the competing Gram matrix is close enough. |
| $L=1$ | The [one-diagonal reduction](single/README.md), [marked refinements](near/README.md) and [last binary cover](narrow/README.md) exclude all positions. |
| $p=1$ | [The fan calculation](fan/README.md) and [the fixed-fan inequalities](fan2/README.md) exclude all 838 representatives at all possible counts. |
| $p=0$, $L\ge2$ | [Matching prices](matching/README.md) and [pair compatibility](matching/POSITIONS.md) restrict the missing diagonals. At $L=2$ [21 positions](near/README.md) survive. At $L\ge3$ the [simultaneous bounds](many/README.md) and [ordered deletions](grouped/README.md) leave 38 positions, each with three or four deletions. |

**3. Determine the last three contact graphs.** Of the 59 positions in the last row, the [2,793 interval tests](finish/replay.txt) exclude 56. [Full adjacency comparisons](transport.py) identify all three survivors with the triangulation of $X$. A flip on a flat diagonal would give another triangulation outside the list. Thus even before the last energy test the hull is known to be simplicial. The [transport table](transport.txt) gives the full relabellings. The exceptional edges are vertex-disjoint, and the same 74 reference edges are contacts in every case.

**4. Exclude the last interval assignments.** Divide the remaining ordinary chords of the twelve-edge orbit at $.815$. The [interval and symmetry checks](finish/README.md) reduce 2,560 assignments to [165 representatives](finish/boxes.txt). The last proof uses labelled harmonic squares, signed transfers across edges and nonnegative weights on the turns between supporting triangles. Choosing the last two functions piecewise affine allows a separate fit for each assignment. Exact interval bounds cover the continuous ranges between the knots.

| Long edges in the numbering of $X$ | Contacts | Assignments checked | Least certified lower bound on $E-U$ |
|---|---:|---:|---:|
| $(0,7),(1,15)$ | 76 | 127 | 0.000008566 |
| $(0,7),(3,4)$ | 76 | 25 | 0.000007413 |
| $(0,7),(1,15),(2,11)$ | 75 | 13 | 0.000029529 |

The [spline proof](closure/README.md) and [all 165 scores](closure/scores.txt) give $E(Y)>U$ on every such assignment, contradicting $E(Y)\le E(X)$. The only possibility is congruence to $X$. This proves the theorem. The displayed margins apply to the last exclusion tests. There is no positive energy gap to arbitrary small perturbations of $X$.

## Reproduction

Run all component commands in this directory, `Certificates/Reference`, or at the top level of the corresponding extracted archive. The [full repository](https://github.com/lukasliehr/Thomson-28-Points) also includes the typeset paper and the separate equilibrium and terminal audits.

The [Worldstream transcripts](logs/worldstream/README.md) record the completed stage-by-stage replay. The [compact archive](https://github.com/lukasliehr/Thomson-28-Points/raw/refs/heads/main/Certificates/Archives/Thomson28-proof-2026-12-17.tar.xz) contains the shorter route and its SHA-256 manifest. In that archive use `python -B verify.py compact --jobs 12`.

The proof consists of the mathematical reductions linked above and their native and Python checkers. It uses exact integers, rational Bernstein bounds and Arb enclosures. The parent construction checks the output of [plantri 5.8](sieve/vendor/plantri.c) against an independent disk recurrence. The two rooted counts are 97,968,165 and 373,267,186. The trust assumptions include the mathematical arguments, the checkers, the compiler, integer arithmetic, Python, NumPy and FLINT/Arb. The numerical fitters propose coefficients. Each exclusion requires a separate rigorous sign or coverage check. The result is a conventional computer-assisted proof and has not undergone external peer review.

Use Linux, Python 3.12, [the pinned dependencies](requirements.txt), GCC and G++ with C++20, OpenMP and signed 128-bit arithmetic. Keep assertions enabled. For the longer route, use this directory or the extracted current archive and run

~~~sh
sha256sum --quiet -c SHA256SUMS
python -B verify.py current --jobs 12
~~~

For just the final fixed certificate, assuming the preceding reductions, run

~~~sh
python -B verify.py closure --jobs 9
~~~

A [shorter route](shallow/README.md) uses the matching inequalities also at 78 and 77 contacts. Run `python -B verify.py compact --jobs 12` to skip both separate enumerations. It uses only 176 additional coefficient sets. The [optional consistency audit](audit/README.md) independently checks the finite lists, relabellings and partitions.

The [terminal replay](closure/replay.txt) needs no numerical search. The full run regenerates numerical proposals in some earlier stages. A different architecture can change those proposals and yield an inconclusive replay. Use a fresh directory with several GB of temporary space. To retain the matching proposals use `--out tmp/match` on a new directory. The full calculation is much longer than the terminal test.

[The verification guide](REPLAY.md) explains the stages and logs. [The strategy notes](ROUTE.md) compare the earlier 15- and 16-point methods with the approach here. [Sources](SOURCES.md) identify the original repositories and dependencies. Intermediate catalogues, files named “remaining” and the historical short-edge archives record earlier stages of the argument. They are superseded by the terminal checks above.
