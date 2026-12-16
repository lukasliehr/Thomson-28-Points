# The Thomson problem for 28 points

**A partial computer-assisted proof, 16 December 2026. Global optimality and uniqueness remain open.**

The [proof strategy and next calculations](ROUTE.md) compare the 15- and 16-point methods, give the new reductions and identify the remaining cases. [Sources](SOURCES.md) include the two pinned repositories. All energies below count each unordered pair once on the unit sphere.

## Main result

The [78-contact theorem](frontier/README.md) now reaches **0.90** without a degree or symmetry assumption. Write $X$ for the [certified tetrahedral equilibrium](local/README.md) and $r_{(78)}(Y)$ for the 78th shortest of the 378 chords, with multiplicity.
$$
\boxed{\quad \nabla_{(S^2)^{28}}E(Y)=0,\quad E(Y)\le E(X),\quad r_{(78)}(Y)\le.90
\quad\Longrightarrow\quad Y\cong X.\quad}
$$

Congruence allows an orthogonal transformation and relabelling. Every chord through .903 is an exposed edge at this energy and stationarity, and a triangulation of the hull has exactly 78 edges. Thus **every different global minimizer would have to leave a nontriangular face** in the graph of chords through .90. Proving that none does would settle global optimality and uniqueness. The remaining cases have between 69 and 77 contacts.

The [compact proof](core/README.md) through .85 and the [previous extension](extend/README.md) through .857 remain available. The [new proof](frontier/README.md) combines a link inequality, a two-ring enumeration and a larger local comparison. Run `python -B triangle.py 3` for the .90 theorem. The [full replay](logs/triangle.txt) took 884.24 seconds on Worldstream with three workers.

## Certified results

The current global bracket and the equilibrium energy are
$$
 310.40156<E_{28}\le E(X)
 =310.49154235820184904127783508071688211016\ldots .
$$
The [local calculation](local/candidate.py) encloses $E(X)$ to 100 decimal places. Its exact parameter box defines one tetrahedron and two 12-point orbits. The symmetry group is the order-12 rotation group $T$. The [coordinate table](local/candidate.txt) has error below $10^{-125}$ per entry. The 100 decimals refer to this equilibrium. The global lower bound is the one in the bracket.

For a triangulated hull $T_Y$ write $M$ for its largest edge chord and $n_d$ for its counts of degree $d$. Join all chords through .90 to form the short-edge graph.

| Domain | Verified restriction |
|---|---|
| Arbitrary global minimizer | [Every chord is above .562](caps/README.md). Every direction has support above .838. [Hull degrees are 4 through 7](valence/README.md), with [at most five fours](profiles87/README.md). |
| Arbitrary global minimizer | [69 to 78 edges](incidence/README.md) in the .90 graph. Its faces are triangles and quadrilaterals apart from at most one pentagon. |
| Exactly 77 contacts | [One quadrilateral](diagonal/README.md). At most three fours, [4,290 possible triangulations](diagonal/remaining.xz), 70,016 marked diagonals. [Graph 221 is excluded](mixed/one/README.md). |
| Any labelling of a different global minimizer | [Aligned displacement](local/README.md) exceeds .38 and squared Gram error exceeds 1.33. |
| At most one four | [22,759 possible maps](pending/distinct.xz) up to relabelling on the full width interval. This is a covering list. |
| All degrees and $M\le .90$ | [Every noncandidate graph excluded](frontier/README.md). The final bound $G_X<2.468$ lies inside the [local comparison](collar/README.md) through 2.480. |
| Degrees five and six, $M\le .92$ | [Five of 437 maps](maps/README.md) remain. They share the same 66 shorter reference edges. |

The [improved support and common-neighbor proofs](long/README.md) give a maximum cofacial chord below 1.078 and a shortest side below .85 in every supporting triangle. The [marked stars](profiles87/README.md) also imply that five fours require at least five long edges. The [previous combined profile file](pending/profiles.txt) has 751 necessary degree and face-count tuples. The [profile checker](sieve/rows.py) combines the restrictions. No sufficiency claim is implicit.

## Verification

The standalone compressed core is below 1 MB. It is the fastest entry point. The original research archive through .857 is retained for comparison. The .90 calculation uses the current sources and data in the repository. Both versions use Python and native C/C++ checkers. No Lean build or earlier proof download is required.

The [isolated check](logs/isolated.txt) took 171.89 seconds with three workers on a busy Worldstream server. The [earlier run](logs/core.txt) took 88.38 seconds. The research checks were run by stage on the same host. These timings apply only to the proved reductions. The scripts use Linux, Bash, GCC and G++ with C++20, OpenMP and signed 128-bit integers, Python 3.12.16, NumPy 2.5.5 and python-flint 0.8.0. Keep assertions enabled. On an extracted copy check the manifest, then run one of these commands with an interpreter that has the [dependencies](requirements.txt).

~~~sh
sha256sum --quiet -c SHA256SUMS
python -B verify.py core --jobs 3
python -B triangle.py 3
python -B verify.py all --jobs 4
~~~

The last command requires the research package and replays the earlier stages. Use the separate triangular command above for the new theorem. On the existing server the corresponding command from the local machine is

~~~sh
ssh -o BatchMode=yes worldstream 'cd ~/N28 && export PATH=$HOME/N16/env/py/bin:$PATH && python -B verify.py all --jobs 4'
~~~

| Stage | Scope and recorded checks |
|---|---|
| `core` | [Complete conditional .85 proof](logs/core.txt), including generation, fitting, interval verification and the stationary comparison |
| `geometry` | [Global geometry and incidence](logs/geometry.txt), including the full-width short-cycle proof |
| `local` | [Unrestricted and stationary local bounds](local/replay.txt) |
| `sieve` | Enumeration and final cells of the core. Requires the core geometry and local arguments. |
| `maps` | [Regular graph cover, penalties, counts and three weak modes](logs/maps.txt) |
| `survey` | [Broader zero- and one-four cover](logs/survey-final.txt), [deduplication](logs/distinct.txt) and pair checks. Use `--out output/frontier` to retain the intermediate lists. |
| `angular` | [Mixed angular checks](logs/angular.txt), [orbit cuts](logs/peel.txt), [final windows](logs/shell.txt) and the three flip paths. Uses the two files compared during `survey`. |
| `extension` | [Two or more fours through .857](logs/extension.txt). Combine with the other stages for the extended theorem. |

The proof depends on the mathematical derivations, the checkers and their arithmetic and compiler runtimes, and completeness of the bundled [plantri](sieve/vendor/plantri.c) minimum-degree-five generator. The graph-fitting process is untrusted. It proposes coefficients checked separately by signed integer arithmetic on continuous intervals. A change of architecture may change proposals and lead to an inconclusive replay. A failed optimizer or a numerically empty sample never proves an exclusion. The scripts check actual coverage, numerical signs and explicit relabellings. Passing all stages verifies the partial results described here. It does not assert global optimality.
