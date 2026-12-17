# Worldstream verification record, 17 December 2026

These are transcripts of a **stage-by-stage replay** for the [global theorem](../../README.md). Every branch completed. The replay used separate processes for independent portions of the proof. The two full commands in the [verification guide](../../REPLAY.md) assemble these checks sequentially. The transcripts do not measure a single invocation of either command.

The host used Linux, Python 3.12.16, GCC and G++ 15.3.0, NumPy 2.5.5 and python-flint 0.8.0. Python ran with assertions enabled and bytecode generation disabled. The thread counts for OpenBLAS, MKL, OpenMP and Rayon were one per process. Commands were run from the reference directory of the corresponding copy. Temporary compiler paths have been shortened to BUILD, the new proposal directory to WORK, and paths within the source tree to relative paths. Trailing whitespace was removed.

## Main replay

| Transcript | Workers requested | Checks |
|---|---:|---|
| [Geometry](geometry.txt) | 10 | The triangular case including both regular rows and the equilibrium check, stronger chord and profile inequalities, full-width parent sweep, degree eight, the one-mark reference graph and its local comparison |
| [Graph lists](graphs.txt) | 10 | Diagonal and disk enumerations, full and marked repricing, high-degree cases, tighter table, fan positions and single deletions |
| [Matching](matching.txt) | 24 | Fresh numerical proposals in WORK and integer checks for the common catalogue, nonedge changes and compatible pairs |
| [Pairs](pairs.txt) | 14 | Two-deletion placements, grouped and individual tests, regular cases and the one- and two-mark refinements |
| [Other counts](others.txt) | 18 | All pentagon representatives, simultaneous tests for at least three quadrilaterals, first-deletion and orbit certificates, then all fixed-count positions |
| [Interval covers](finish.txt) | 10 | Final single diagonal, all 2,793 ordinary leaf tests, identification of the three survivors and the 165 assignments, plus the optional local orbit comparison |
| [Spline certificates](closure.txt) | 6 | All three lists of assignment inequalities, with minimum surplus 7,413 billionths over $U$ |

The matching calculation wrote fresh proposals and checked the recorded lists. Both consumers, pairs and other counts, used this same WORK directory. Computations that compare their results with checked-in tables can be scheduled in parallel with consumers of those tables. Every producing stage has to pass its table comparison. An intermediate negative bound means that the case must go to a later check.

## Additional checks and the compact route

* The [wide sweep](parents.txt) was run again with the [independent disk counter](../../parents/README.md) integrated. It verified the very two files used by the search and reproduced the 22,759 records. The counter also passed under the undefined-behavior sanitizer. Negative controls on the 27-vertex list separately removed one record, replaced the last record by a duplicate and transposed two neighbours in one cyclic list. Each caused the expected rejection.
* The compact route stops the full-width repricing immediately after the same 4,702-row comparison in the graph transcript. For the six high-degree pairs the original run read the residual count list. The [current selector](../../high/run.py) was checked directly on the 751-row link table. It gives the same six pairs, with the same four disk runs $(2,4),(2,5),(3,4),(4,4)$.
* The [low-count check on the three passes](early.txt) used the exact first, second and third integer score tables written in WORK. The active indices of passes two and three were recomputed before taking the componentwise maximum. The compact driver makes this check directly on the in-memory scores at the corresponding point.
* The [low-count witnesses](compact-low.txt), [reduced interval cover](compact-endgame.txt) and [spline witnesses](compact-closure.txt) were checked in an extracted compact archive. The selected ordinary arrays exclude 2,254 regions and the bit unions reach 1,024, 1,024 and 512 assignments. The remaining 165 obligations are exactly those read by the spline checker.
* The [original join](joinclassic.txt), [joint join](joincompact.txt), [transport](transport.txt) and [interval representatives](boxes.txt) were checked again after separating the two low-count routes. The [additional audit](audit.txt) independently counts automorphisms, tests placement coverage and checks the rational volumes of the initial interval partitions.

These transcripts record the computations. The proof relies on the [mathematical reductions](../../PROOF.md) and on the sign, enumeration and coverage checks described there. No external review is implied.
