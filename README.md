# The Thomson problem for 28 points

**A partial computer-assisted proof, 16 December 2026. Global optimality and uniqueness remain open.**

The [proof strategy and next calculations](ROUTE.md) compare the 15- and 16-point methods, give the new reductions and identify the remaining cases. [Sources](SOURCES.md) include the two pinned repositories. All energies below count each unordered pair once on the unit sphere.

## Main result

Write $X$ for the [certified tetrahedral equilibrium](local/README.md) and $r_{(78)}(Y)$ for the 78th shortest of the 378 chords, with multiplicity. The [78-contact theorem](frontier/README.md) gives
$$
\boxed{\quad \nabla_{(S^2)^{28}}E(Y)=0,\quad E(Y)\le E(X),\quad r_{(78)}(Y)\le.90
\quad\Longrightarrow\quad Y\cong X.\quad}
$$

Congruence allows an orthogonal transformation and relabelling. The [combined list](remaining.txt) covers any noncongruent global minimizer by **208 possible hull triangulations** up to relabelling. Every triangulation of such a minimizer's convex hull has only degrees four to seven, **at most one four and at most two sevens**. With at least 76 chords through .90, only **eleven triangulations** remain possible. Each has twelve vertices of degree five and sixteen of degree six. The candidate itself has those degree counts.

The global energy bracket is
$$
 310.440968\le E_{28}\le E(X)
 =310.49154235820184904127783508071688211016\ldots .
$$

The [equilibrium calculation](local/candidate.py) encloses $E(X)$ to 100 decimal places. Its exact parameter box defines one tetrahedron and two 12-point orbits with the order-12 tetrahedral rotation group. The [coordinate table](local/candidate.txt) has error below $10^{-125}$ per entry. The 100 decimals refer to this equilibrium. The lower bound is assembled below.

## Where the bound comes from

Take a global minimizer. Compactness and divergence at collision give existence and stationarity. Every pair through .903 is an [exposed edge](caps/EXPOSURE.md), so every triangulation $T$ of the hull contains the graph $H$ of chords through .90. Write $L=78-|E(H)|$. The [polygon argument](incidence/GEOMETRY.md) gives $L=q+2p$, where $q,p$ count quadrilateral and pentagonal faces of $H$. All other faces are triangles. One has $L\le9$ and $p\le1$.

| Case | Certified lower bound or conclusion |
|---|---|
| $L=0$ | [Congruent to the candidate](frontier/README.md) |
| $L=1$ | [Energy above 310.481748471](single/README.md) |
| $p=0$, $2\le L\le6$ | [Energy at least 310.440968](matching/README.md). The minimum certified surplus over $310.491543$ is $-50575$ millionths. |
| $p=1$ or $L\ge7$ | [Integer incidence charges](residual/roles.py) give energy above 310.44311. |
| Two quadrilaterals alone | [Energy at least 310.464902317](matching/POSITIONS.md#two-quadrilaterals) |
| One pentagon alone | [Energy at least 310.480343](fan/ANGULAR.md) |

The first four rows exhaust the problem. The last two give sharper bounds when $L=2$. All use the convention $E=\sum_{i<j}1/\|x_i-x_j\|$.

## What remains

Every different minimizer has **69 to 77 contacts**. The graph enumeration covers every degree profile. The surviving graph and chord conditions are necessary, and existence of a realization is unknown.

| Nontriangular faces | Remaining possibilities |
|---|---|
| One quadrilateral | [14 marked classes](single/orbits.txt) on 4 hulls, representing 17 placements |
| Two quadrilaterals | [311 classes on 11 hulls](matching/POSITIONS.md#two-quadrilaterals), representing 697 placements |
| One pentagon alone | [10 rooted classes](fan/ANGULAR.md) on 4 hulls, representing 22 placements |
| Three to nine quadrilaterals and no pentagon | [Compatible diagonal pairs](matching/allowed.xz) for each count, on at most 181 hulls |
| A pentagon and one to five quadrilaterals | [Fixed fan positions](fan/ANGULAR.md) on at most 142 hulls per count |

Use [remaining.txt](remaining.txt) for the union. A hull number is a zero-based line index in [residual/hulls.xz](residual/hulls.xz). The next two columns are $n_4,n_7$ in $T$. The final columns give possible $L$ without and with a pentagon, one digit per count. A dash means no case. The [checker](remaining.py) combines the verified lists and reports [1,514 hull/count combinations and 75 count profiles](logs/remaining.txt). The same hull can occur in more than one case.

## Mathematical reductions

* [Geometric certificates](caps/README.md) give separation above .562 and support above .838. [Stronger bounds](long/README.md) give cofacial chords below 1.078, a shortest side below .85 in every supporting triangle, and a common-contact interval through 1.16.
* [Link inequalities and a two-ring construction](valence/README.md) eliminate degree eight. [Six high-degree families](high/README.md) are closed by two further link inequalities and four disk enumerations. This makes the 4,702-row cover exhaustive and gives a [3,695-row refinement](high/reduced.xz).
* [Simultaneous angular inequalities](matching/README.md) handle all possible deleted-edge matchings on a triangulation. [Vertex charges and pair tests](matching/POSITIONS.md) restrict the remaining positions. The [pentagon calculation](fan/README.md) separates the central face and the two ears of a fan.
* For every labelling a different global minimizer has [aligned displacement above .38 and squared Gram error above 1.33](local/README.md). The [stronger comparison](collar/README.md) reaches 2.480 in the triangular branch.

## Verification

The standalone compressed core is below 1 MB. It is the fastest entry point. The original research archive through .857 is retained for comparison. The .90 and full-interval results use the current repository sources and data. Run `python -B package.py` to build a standalone archive of the exact source and certificate files in the root manifest. Both versions use Python and native C/C++ checkers. No Lean build or earlier proof download is required.

The [isolated core check](logs/isolated.txt) took 171.89 seconds with three workers on a busy Worldstream server. The [earlier run](logs/core.txt) took 88.38 seconds. The [triangular proof](logs/triangle.txt) took 884.24 seconds on Worldstream with three workers. The [77-contact run](logs/single.txt) and [matching run](logs/matching.txt) regenerated their trial factors. The [affine calculations](logs/projection.txt), [pair passes](matching/pair-runs.txt) and [fixed-fan refinement](logs/pentagons.txt) were checked by stage. The combined command assembles these checks. These timings apply only to the proved reductions. The scripts use Linux, Bash, GCC and G++ with C++20, OpenMP and signed 128-bit integers, Python 3.12.16, NumPy 2.5.5 and python-flint 0.8.0. Keep assertions enabled. On an extracted copy check the manifest, then run one of these commands with an interpreter that has the [dependencies](requirements.txt).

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
| `current` | [Triangular theorem](logs/triangle.txt), [wide parent catalogue](logs/broad.txt), [degree-eight exclusion](logs/valence.txt), [one-diagonal prices](logs/diagonal.txt), [marked angular check](logs/marked-angular.txt), [matching checks](matching/README.md), [fan tests](fan/ANGULAR.md) and [combined counts](logs/remaining.txt) |
| `core` | [Complete conditional .85 proof](logs/core.txt), including generation, fitting, interval verification and the stationary comparison |
| `geometry` | [Global geometry and incidence](logs/geometry.txt), including the full-width short-cycle proof |
| `local` | [Unrestricted and stationary local bounds](local/replay.txt) |
| `sieve` | Enumeration and final cells of the core. Requires the core geometry and local arguments. |
| `maps` | [Regular graph cover, penalties, counts and three weak modes](logs/maps.txt) |
| `survey` | [Broader zero- and one-four cover](logs/survey-final.txt), [deduplication](logs/distinct.txt) and pair checks. Use `--out output/frontier` to retain the intermediate lists. |
| `angular` | [Mixed angular checks](logs/angular.txt), [orbit cuts](logs/peel.txt), [final windows](logs/shell.txt) and the three flip paths. Uses the two files compared during `survey`. |
| `extension` | [Two or more fours through .857](logs/extension.txt). Combine with the other stages for the extended theorem. |

The proof depends on the mathematical derivations, the checkers and their arithmetic and compiler runtimes, and completeness of the bundled [plantri](sieve/vendor/plantri.c) minimum-degree-five generator. The graph-fitting process is untrusted. It proposes coefficients checked separately by signed integer arithmetic on continuous intervals. A change of architecture may change proposals and lead to an inconclusive replay. A failed optimizer or a numerically empty sample never proves an exclusion. The scripts check actual coverage, numerical signs and explicit relabellings. Passing all stages verifies the partial results described here. It does not assert global optimality.
