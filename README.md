# The Thomson problem for 28 points

**A partial computer-assisted proof, 16 December 2026. Global optimality and uniqueness remain open.**

The [proof strategy and next calculations](ROUTE.md) compare the 15- and 16-point methods, give the new reductions and identify the remaining cases. [Sources](SOURCES.md) include the two pinned repositories. All energies below count each unordered pair once on the unit sphere.

## Main result

Write $X$ for the [certified tetrahedral equilibrium](local/README.md), $H(Y)$ for the graph of chords of length at most $.90$ and $E(Y)=\sum_{i<j}1/\|y_i-y_j\|$. The [77-contact theorem](narrow/README.md) gives
$$
\boxed{\quad \nabla_{(S^2)^{28}} E(Y)=0,\quad E(Y)\le E(X),\quad |E(H(Y))|\ge77
\quad\Longrightarrow\quad Y\cong X.\quad}
$$
Congruence allows an orthogonal transformation and relabelling. The [full reduction](finish/README.md) gives a stronger description of the possible exceptions. Any noncongruent stationary competitor with energy at most $E(X)$ has **75 or 76 contacts**. In a suitable labelling, its entire contact graph is obtained from the 78-edge graph of $X$ by deleting **two or three vertex-disjoint edges** in one twelve-edge orbit. The nontriangular contact faces are vertex-disjoint quadrilaterals. All contact degrees and all hull triangulation degrees are five or six.

There are [16 marked triangulations](remaining.txt) on just **two hulls**, giving [eight contact graphs](templates.txt). [The transport table](transport.txt) gives the full vertex permutation and actual choice of diagonals for every row. The necessity of these conditions does not establish that any such competitor exists.

The global energy bracket is
$$
 310.480068539\le E_{28}\le E(X)
 =310.49154235820184904127783508071688211016\ldots .
$$

The [equilibrium calculation](local/candidate.py) encloses $E(X)$ to 100 decimal places. Its exact parameter box defines one tetrahedron and two 12-point orbits with the order-12 tetrahedral rotation group. The [coordinate table](local/candidate.txt) has error below $10^{-125}$ per entry. The 100 decimals refer to this equilibrium.

## Proof of the lower bound

Compactness and divergence at collision give a global minimizer, which is stationary and has energy at most $E(X)<U=310.491543$. Every pair through $.903$ is an [exposed edge](caps/EXPOSURE.md), so every triangulation $T$ of the actual hull contains $H=H(Y)$. Write $L=78-|E(H)|$. The [polygon argument](incidence/GEOMETRY.md) gives $L=q+2p\le9$, where $q,p$ count quadrilateral and pentagonal faces and $p\le1$. All other faces are triangles.

| Case | Verified conclusion |
|---|---|
| $L=0$ | [Congruent to the candidate](frontier/README.md) |
| $L=1$ | [Excluded](narrow/README.md) |
| Any pentagon | [Excluded for all six possible quadrilateral counts](fan2/README.md) |
| $L\ge5$, no pentagon | [Excluded by matching, ordering and complete assignments](grouped/README.md) |
| $L=4$, no pentagon | [Excluded by the final interval checks](finish/README.md) |
| $L=3$, no pentagon | [Six marked rows, energy at least 310.480419732](remaining.txt) |
| $L=2$, no pentagon | [Ten marked rows, energy at least 310.480068539](remaining.txt) |

For a retained row the third column $b$ certifies $E(Y)\ge U+10^{-9}b$. Take the minimum over the exhaustive list. [The combined checker](remaining.py) reproduces these [bounds and counts](logs/remaining.txt).

## What remains

The first column of [remaining.txt](remaining.txt) is the zero-based line index in [hulls.xz](residual/hulls.xz). The second column is $L$. Following the bound are all $L$ deleted indices among the 78 lexicographically sorted edges, starting at zero. Hulls 370 and 1235 correspond to regular rows 40 and 221. In each triangulation every deleted edge joins degree-six vertices and has two degree-five opposite vertices.

[The graph comparison](transport.py) uses the exact candidate coordinates to obtain a common labelling. The remaining cases can be approached through the actual supporting triangulations or through the eight graphs in the candidate labels. The latter description preserves all contacts. A restored candidate diagonal can differ from the actual supporting diagonal. The [next reductions](ROUTE.md) use this distinction.

## Mathematical reductions

* [Geometric certificates](caps/README.md) give separation above .562 and support above .838. [Stronger bounds](long/README.md) give cofacial chords below 1.078, a shortest side below .85 in every supporting triangle, and a common-contact interval through 1.16.
* [Link inequalities and a two-ring construction](valence/README.md) eliminate degree eight. [Six high-degree families](high/README.md) are closed by two further link inequalities and four disk enumerations. This makes the 4,702-row cover exhaustive and gives a [3,695-row refinement](high/reduced.xz).
* [Simultaneous angular inequalities](matching/README.md) handle all possible deleted-edge matchings on a triangulation. [Vertex charges and pair tests](matching/POSITIONS.md) restrict the remaining positions. The [pentagon calculation](fan/README.md) separates the central face and the two ears of a fan.
* For every labelling a different global minimizer has [aligned displacement above .38 and squared Gram error above 1.33](local/README.md). The [stronger comparison](collar/README.md) reaches 2.480 in the triangular branch.

## Verification

The standalone compressed core is below 1 MB. It is the fastest entry point. The original research archive through .857 is retained for comparison. The .90 and full-interval results use the current repository sources and data. Run `python -B package.py` to build a standalone archive of the exact source and certificate files in the root manifest. Both versions use Python and native C/C++ checkers. No Lean build or earlier proof download is required.

The [isolated core check](logs/isolated.txt) took 171.89 seconds with three workers on a busy Worldstream server. The [earlier run](logs/core.txt) took 88.38 seconds. The [triangular proof](logs/triangle.txt) took 884.24 seconds on Worldstream with three workers. The [77-contact run](logs/single.txt) and [matching run](logs/matching.txt) regenerated their trial factors. The [affine calculations](logs/projection.txt), [pair passes](matching/pair-runs.txt) and [fixed-fan refinement](logs/pentagons.txt) were checked by stage. The [pentagon](fan2/replay.txt), [degree](many/replay.txt), [single](narrow/base.txt), [last boxes](narrow/last.txt), [double](near/two.txt), [ordered](grouped/counts.txt), [fixed-count](grouped/terminal.txt) and [final](finish/replay.txt) runs were also verified by stage. The combined command assembles these checks. These timings apply only to the proved reductions. The scripts use Linux, Bash, GCC and G++ with C++20, OpenMP and signed 128-bit integers, Python 3.12.16, NumPy 2.5.5 and python-flint 0.8.0. Keep assertions enabled. On an extracted copy check the manifest, then run one of these commands with an interpreter that has the [dependencies](requirements.txt).

~~~sh
sha256sum --quiet -c SHA256SUMS
python -B verify.py current --jobs 3
python -B triangle.py 3
python -B verify.py core --jobs 3
~~~

The first command after the hash check includes the triangular theorem. Use `--out tmp/match` on a fresh directory to keep the numerical proposals. Allow several GB of temporary space. The other two proof commands replay smaller subsets. The historical `all` mode replays the earlier stages through .857. To replay the latest reduction on the existing server from the local machine, run

~~~sh
ssh -o BatchMode=yes worldstream 'cd ~/N28 && export PATH=$HOME/N16/env/py/bin:$PATH && python -B verify.py current --jobs 3'
~~~

| Stage | Scope and recorded checks |
|---|---|
| `current` | [Triangular theorem](logs/triangle.txt), [wide parent catalogue](logs/broad.txt), [degree-eight exclusion](logs/valence.txt), [one-diagonal prices](logs/diagonal.txt), [marked angular check](logs/marked-angular.txt), [matching checks](matching/README.md), [pentagon exclusion](fan2/README.md), [ordered deletions](grouped/README.md), [combined counts](logs/remaining.txt) and [transport](logs/transport.txt) |
| `core` | [Complete conditional .85 proof](logs/core.txt), including generation, fitting, interval verification and the stationary comparison |
| `geometry` | [Global geometry and incidence](logs/geometry.txt), including the full-width short-cycle proof |
| `local` | [Unrestricted and stationary local bounds](local/replay.txt) |
| `sieve` | Enumeration and final cells of the core. Requires the core geometry and local arguments. |
| `maps` | [Regular graph cover, penalties, counts and three weak modes](logs/maps.txt) |
| `survey` | [Broader zero- and one-four cover](logs/survey-final.txt), [deduplication](logs/distinct.txt) and pair checks. Use `--out output/frontier` to retain the intermediate lists. |
| `angular` | [Mixed angular checks](logs/angular.txt), [orbit cuts](logs/peel.txt), [final windows](logs/shell.txt) and the three flip paths. Uses the two files compared during `survey`. |
| `extension` | [Two or more fours through .857](logs/extension.txt). Combine with the other stages for the extended theorem. |

The proof depends on the mathematical derivations, the checkers and their arithmetic and compiler runtimes, and completeness of the bundled [plantri](sieve/vendor/plantri.c) minimum-degree-five generator. The graph-fitting process is untrusted. It proposes coefficients checked separately by signed integer arithmetic on continuous intervals. A change of architecture may change proposals and lead to an inconclusive replay. A failed optimizer or a numerically empty sample never proves an exclusion. The scripts check actual coverage, numerical signs and explicit relabellings. Passing all stages verifies the partial results described here. It does not assert global optimality.
