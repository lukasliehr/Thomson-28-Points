# Verification guide

The [proof manuscript](PROOF.md) and [outline](README.md) reduce global optimality and uniqueness to exclusion of three lists of intervals. The [terminal comparison](closure/README.md) closes all of them. This file describes how to check the numerical and finite parts. The geometric arguments accompanying the programs are part of the proof.

The [integrated compact replay](https://github.com/lukasliehr/Thomson-28-Points/tree/main/Certificates/Logs) checks all 52 steps in one invocation. The earlier [Worldstream record](logs/worldstream/README.md) gives the measured stage runs, parallel scheduling, updated parent check and the additional compact checks.

## Running the checks

Use Linux with GCC and G++ supporting C++20, OpenMP and signed 128-bit arithmetic, and Python 3.12 with the [pinned packages](requirements.txt). The proof does not call an external service. For the longer route, start in `Certificates/Reference` or the extracted current archive and run

~~~sh
sha256sum --quiet -c SHA256SUMS
python -B verify.py current --jobs 12
~~~

The component notes use this directory as their working directory. The script sets numerical-library thread counts to one and accepts 1 through 32 workers. Keep assertions enabled in Python and the native code. A full replay generates short-lived C/C++ binaries, graph lists, and numerical proposals. Allow several GB of temporary space. Passing `--out tmp/match` on a fresh directory retains matching proposals. The verification is designed for Linux fork semantics. Runtime depends on compiler, hardware and concurrent workloads. The terminal comparison alone is much shorter.

~~~sh
python -B verify.py closure --jobs 9
~~~

The second command assumes [the 165 assignments](finish/boxes.txt) and all preceding geometric reductions. It reads fixed integer witnesses with no optimizer. The [last-stage log](closure/replay.txt) and [individual surplus bounds](closure/scores.txt) supply exact comparison targets. The other modes of [verify.py](verify.py) include historical partial proofs. In particular `core` is the earlier $.85$ result and `all` is the historical collection of component checks.

## Shorter global verification

The [joint calculation](shallow/README.md) proves the same result with one common graph catalogue for zero, one and several deletions. It also avoids the large single-mark searches. To use it run

~~~sh
python -B verify.py compact --jobs 12
~~~

The optional `--parallel` switch schedules the same compact commands in groups. It runs up to three programs concurrently. It checks every subprocess exit status and the number of completed commands. The separate matching consumers start only once the proposal directory has been created and verified. Other steps compare against fixed tables. All producers of these tables must also pass their comparisons.

The [smaller last cover](shallow/README.md#a-smaller-last-cover) replaces 2,793 ordinary leaf tests with 2,254 and an explicit mask union. Both global commands include the same last spline check. For the compact distribution use `python -B package.py --compact`. It omits binary witnesses for superseded or optional branches. The [independent combinatorial checks](audit/README.md) on the historical intermediate lists are intended for the full repository. They can be run with `python -B audit/check.py`.

## Where the coverage is checked

| Scope | Program and record |
|---|---|
| Equilibrium, separation, exposure and support | [Candidate](local/candidate.py), [cap inequalities](caps/README.md) and [stronger chord restrictions](long/README.md) |
| Face and degree restrictions | [Incidence](incidence/README.md), [separators](separators/README.md), [profiles](profiles87/README.md) |
| No deletion | [Triangular theorem](triangle.py) including the candidate comparison, [log](logs/triangle.txt) |
| Parent generation | [Rooted recurrence and complete map codes](parents/README.md), [check](parents/replay.txt) |
| Full hull domain | [Wide parent catalogue](logs/broad.txt), [degree eight](logs/valence.txt), [disk construction](disk/README.md), [higher profiles](high/README.md) |
| One deletion | [Candidate map](mixed/one/README.md), [price corrections](diagonal/README.md), [repricing](residual/README.md), [single marks](single/README.md), [13 classes](near/one.txt), [last class](narrow/README.md) |
| A pentagon | [Central triangle and two ears](fan/README.md), [all positions and counts](fan2/replay.txt) |
| Two or more independent deletions in the dual | [Matching and count tests](matching/README.md), [compatible pairs](matching/POSITIONS.md), [two deletions](near/two.txt), [at least three](many/replay.txt) |
| Ordered deletion sets | [First member and orbits](grouped/counts.txt), [fixed counts](grouped/terminal.txt) |
| Specified contact graphs | [59 positions](finish/replay.txt), [intersection](logs/remaining.txt), [transport](logs/transport.txt), [symmetry](finish/boxes-run.txt) |
| Final exclusions | [Fixed splines](closure/check.py), [log](closure/replay.txt) |

The catalogue of the actual hull is an overestimate, and edges deleted from that triangulation specify the contact graph. A check on one graph can transfer to another only with a verified relabelling of all relevant edges. The three exceptional rows in [remaining.txt](remaining.txt) are an **intermediate** list. The signs in [open.txt](finish/open.txt) refer to the end of one earlier cover. The [spline witnesses](closure/spline.npz) are new inequalities on the assignments after relabelling.

## Trust and reproducibility

* Integer arrays, rational Bernstein inequalities, interval arithmetic with Arb, and explicit graph and interval covers justify exclusions. A numerical optimizer may suggest an inequality or an order for trying cases. A failed trial cannot eliminate a case. In several earlier stages the proposals are regenerated to save certificate space, so numerical differences on another architecture may give an inconclusive replay.
* The [parent checker](parents/count.cpp) establishes the validity, distinctness and completeness of the output of [plantri](sieve/vendor/plantri.c) for both orders. Run it separately with `python -B sieve/run.py --parents`. [The inverse operations](core/README.md#3-covering-all-the-maps) and the [disk recursion](disk/README.md) provide the additional coverage arguments. The code, arithmetic libraries, compiler and runtimes remain part of the trusted implementation.
* The repository records mathematical arguments, executables in source form, coefficients, coverage ledgers and logs. A checksum authenticates the files against a manifest. The sign and coverage tests themselves must still be run. No claim of independent peer review or formal verification is made.

## Building the source archives

In a full checkout, run `python -B package.py` here to produce
`output/Thomson28-current.tar.xz`. Use `python -B package.py --compact`
for `output/Thomson28-compact.tar.xz`. This creates an archive with its
own manifest and the selected ordinary arrays. The additional audits and
paper are distributed separately in the main repository.
