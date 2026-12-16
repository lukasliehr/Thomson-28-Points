# The 28-point Thomson problem, short-edge theorem

This is a computer-assisted proof of a conditional theorem. This small package is restricted to that theorem. The full proof in the research repository also treats longer edges. Start with [the statement and proof](core/README.md). Every competing global minimizer must have **fewer than 78 chords of length at most .85**. The trial configuration has 78 such chords. No symmetry is assumed in the exclusion.

Run from the root of this extracted package, with assertions enabled, on Linux with Python 3.12, GCC and G++ with OpenMP and signed 128-bit integers. Install [the dependencies](requirements.txt) in a virtual environment. The verification itself is offline.

~~~sh
sha256sum --quiet -c SHA256SUMS
python -B verify.py core --jobs 3
~~~

The driver compiles the bundled programs to temporary directories. The arithmetic uses exact integers, rationals and rigorous Arb balls. The proof includes the geometric arguments in these notes, the [independent count](parents/README.md) checking the output of plantri 5.8, the checkers and their compiler and arithmetic libraries. A numerical optimizer proposes factors for three graph passes during the run. Only independent integer tests can reject graphs. On a different processor a change of proposal can cause an inconclusive replay, which must be investigated.

Only the core target is included here. Some supporting notes also describe optional searches, larger edge cutoffs, analytic results and replays in the research version. The other targets, data and their links require that version. In particular use the stationary local comparison only, and use [five.npz](core/five.npz) with [five.py](core/five.py). For the global geometric inputs use the first support bound, the pair and exposure bounds and the common-neighbor test. [The core log](logs/core.txt) records one run.
