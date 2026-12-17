# Verification records

These transcripts are from Worldstream on 17 December 2026. All native
programs were compiled on that host. The proof and all inputs are available
in [Reference](../Reference). Reproduction requires no server access.

## Global verification

All 52 checks passed in 3,034.93 seconds of wall time. This timing includes
compilation and regeneration of the required numerical proposals. The
additional audits below were run separately.

The [complete transcript](compact.txt) is a single invocation of the compact
route from a clean copy of `Certificates/Reference`. The output directory for
regenerated proposals was new. The equivalent command with a local directory
named WORK is

~~~sh
python -B verify.py compact --parallel --jobs 20 --out WORK
~~~

The driver scheduled 52 commands in six groups. It allowed up to three
concurrent programs, each with a worker setting of at most 20. The matching
calculation produced the common proposals before the three groups consuming
them ran. Other stages can check the same immutable ledger independently.
A later stage's success is conditional on every earlier producer verifying
its table. The driver requires all exit statuses to be zero and the completed
command count to agree with the plan. Intermediate negative scores mean
that the position goes to a later test.

The environment used Linux, Python 3.12.16, GCC and G++ 15.3.0, NumPy 2.5.5
and python-flint 0.8.0. Assertions were enabled. The numerical library thread
counts were one per process. Absolute temporary paths in this log are
abbreviated to BUILD and WORK, and paths within the reference tree are
relative. Trailing whitespace was removed.

The [earlier stage transcripts](../Reference/logs/worldstream/README.md)
also cover the longer route with separate 77- and 78-contact searches.

## Further checks

| Record | What it checks |
| --- | --- |
| [Independent arithmetic and coverage](../Independent/replay.txt) | Restricted energy gradient by integer intervals, all supporting triples, new prices for 2,419 inequalities, partition volumes and all remaining binary words |
| [Reproduction of the independent ledgers](independent.txt) | Second run comparing all recomputed integral scores with the published files |
| [Undefined-behavior sanitizer](spline-sanitized.txt) | All 165 spline inequalities in the second C++ verifier with GCC's sanitizer enabled |
| [Combinatorial audit](../Reference/audit/replay.txt) | Discrete graph and orbit lists, ordered deletions, relabellings and interval coverage in the original reduction |
| [Negative controls](controls.txt) | Expected rejection of disabled assertions, a wrong coordinate, an omitted record, a duplicate mask and a zero spline witness |
| [Distribution checks](distribution.txt) | Command comparison, integrity of the reduced arrays, loading all 50 distinct compact scripts and checking the final splines in an extracted archive with a clean Python environment |

The launcher received one path-handling correction during the global run.
It now resolves a relative `--out` before changing directory. The global
run started in the reference directory, where both versions resolve that
argument to the same location. The distribution checks compared all 52
command lines in both modes and from both working directories. All component
checkers and proof inputs were identical. Other changes inside the reference
tree concerned packaging, documentation and shortening machine-specific paths
in a historical transcript.

These are computational checks with separate implementations of selected
arguments. The [paper](../../AnalyticArguments/analytic_arguments.pdf)
specifies the mathematical reductions, the scope of each check and the
remaining implementation assumptions.
