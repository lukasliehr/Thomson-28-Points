# The Thomson problem for 28 points

**A partial computer-assisted proof, 16 December 2026. Global optimality and uniqueness remain open.**

The [proof strategy and next calculations](ROUTE.md) compare the 15- and 16-point methods, give the new reductions and identify the remaining cases. [Sources](SOURCES.md) include the two pinned repositories. All energies below count each unordered pair once on the unit sphere.

## Main result

Let \(X\) be the [certified tetrahedral equilibrium](local/README.md), and \(r_{(78)}(Y)\) the 78th shortest of the 378 chords of \(Y\), counted with multiplicity. The checks and geometric arguments give the implication
\[
 \boxed{\quad \nabla_{S^2} E(Y)=0,\quad E(Y)\le E(X),\quad
 r_{(78)}(Y)\le0.857\quad\Longrightarrow\quad Y\cong X.\quad}
\]
Here stationarity is required at every charge and congruence permits an orthogonal transformation and relabelling. No graph, degree or symmetry of the competitor is prescribed. Every chord through 0.903 is an exposed edge at this energy and stationarity. Therefore 78 chords through 0.857 necessarily fill a triangulation. This is equivalent to having some triangulation of the hull with **all** its edges at most 0.857, including any diagonals added to polygonal facets.

The [small proof](core/README.md) reaches **0.85** with a single table of 165 triangle prices and five final angular witnesses. The [extended proof](extend/README.md) reaches **0.857** by a wider enumeration, six edge-orbit cuts and two additional marked-vertex bounds. Both thresholds strictly exceed the actual longest hull chord of \(X\), which is below .813762.

In particular it remains to exclude a different minimizer with **at most 77 chords through 0.857**. Proving that every minimizer has 78 such chords would settle the problem. A bound on only the exposed edges of a nonsimplicial hull would need a separate check on the missing diagonals.

## Certified results

The current global bracket and the equilibrium energy are
\[
 310.40156<E_{28}\le E(X)
 =310.49154235820184904127783508071688211016\ldots .
\]
The [local calculation](local/candidate.py) encloses \(E(X)\) to 100 decimal places. Its exact parameter box defines one tetrahedron and two 12-point orbits. The symmetry group is the order-12 rotation group \(T\). The [coordinate table](local/candidate.txt) has error below \(10^{-125}\) per entry. The 100 decimals refer to this equilibrium. The global lower bound is the one in the bracket.

For a triangulated hull \(T_Y\) write \(M\) for its largest edge chord and \(n_d\) for its counts of degree \(d\). Join all chords through .90 to form the short-edge graph.

| Domain | Verified restriction |
|---|---|
| Arbitrary global minimizer | [Every chord is above .562](caps/README.md). Every direction has support above .838. Hull degrees are 4 through 8 and \(n_4\le6\). |
| Arbitrary global minimizer | [69 to 78 edges](incidence/README.md) in the .90 graph. Its faces are triangles and quadrilaterals apart from at most one pentagon. |
| Any labelling of a different global minimizer | [Aligned displacement](local/README.md) exceeds .38 and squared Gram error exceeds 1.33. |
| At most one four | [22,759 possible maps](pending/distinct.xz) up to relabelling on the full width interval. This is a covering list. |
| At most one four and \(M\le .90\) | [Five maps](ROUTE.md#3-established-restrictions-on-the-hard-cases), each within three diagonal flips of the candidate. |
| At most one four and \(M\le .87\) | Only the candidate graph. A noncongruent competitor has \(1.33<G<1.801\). Only the twelve longest reference edges can exceed .815. At least five do so. |
| Degrees five and six, \(M\le .92\) | [Five of 437 maps](maps/README.md) remain. They share the same 66 shorter reference edges. |

The two five-map lists have different hypotheses and different members. The [combined profile file](pending/profiles.txt) has 751 necessary degree and face-count tuples. The [profile checker](sieve/rows.py) combines the restrictions. No sufficiency claim is implicit.

## Verification

The standalone compressed core is below 1 MB. It is the fastest entry point. The research archive also includes the broader proof, replay logs, the remaining lists, and optional search code. Both versions use Python and native C/C++ checkers. No Lean build or earlier proof download is required.

The [isolated check](logs/isolated.txt) took 171.89 seconds with three workers on a busy Worldstream server. The [earlier run](logs/core.txt) took 88.38 seconds. The research checks were run by stage on the same host. These timings apply only to the proved reductions. The scripts use Linux, Bash, GCC and G++ with C++20, OpenMP and signed 128-bit integers, Python 3.12.16, NumPy 2.5.5 and python-flint 0.8.0. Keep assertions enabled. On an extracted copy check the manifest, then run one of these commands with an interpreter that has the [dependencies](requirements.txt).

~~~sh
sha256sum --quiet -c SHA256SUMS
python -B verify.py core --jobs 3
python -B verify.py all --jobs 4
~~~

The last command requires the research package. On the existing server the corresponding command from the local machine is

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
