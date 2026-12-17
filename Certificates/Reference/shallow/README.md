# A single catalogue for all contact counts

The compact proof avoids separate map enumerations at 78 and 77 contacts. It uses the same full-width catalogue and three angular passes for **all** deletion counts from zero through nine. The extra fixed archive is below 1 MB. This route reaches the same two short-graph comparisons and the same one-edge comparisons as the longer route.

## No dependence on short-graph classifications

Use the [geometric and incidence restrictions](../incidence/README.md), [separators](../separators/README.md) and [full-domain profile tests](../profiles87/README.md). Degrees are four through seven after [valence](../valence/README.md). Write $f=n_4$, $b=n_7$. There are at most five fours.

* For $f\le1$, [the wide sweep](../sieve/run.py) regenerates [the parent list](../pending/distinct.xz) from the [independently counted](../parents/README.md) 27- and 28-vertex plantri families and the two inverse operations. The degree-eight test removes the 94 records with an eight.
* For $2\le f\le5$ and $0\le b\le3$, use [the two-ring enumeration](../residual/README.md#1-the-full-chord-interval). The `--hulls-only` switch in [reprice.py](../residual/reprice.py) stops after checking the [4,702 hulls](../residual/hulls.xz). The single-deletion lists are not input to this part.
* For $f\ge2$ and $b\ge4$, [the full-interval link table](../profiles87/link-profiles.txt) has exactly six possible degree pairs with $n_8=0$. Every such row has $L\ge2$ and no pentagon. [The high-degree checker](../high/run.py) reads that table directly, before any restriction to positive deletion count. [Its proof](../high/README.md) eliminates all six pairs.

After [tightening](../high/tighten.py), the same 3,695 hulls suffice for every $L$. In particular this reasoning makes no use of either the 78-contact theorem or the earlier one-mark search. The pentagon proof proceeds independently on the full catalogue. The rest of this section uses no pentagon.

## Reusing three simultaneous angular passes

For a fixed $T$, the [matching inequality](../matching/README.md) holds also at $L=0,1$. At zero choose the empty matching. At one choose one arbitrary edge of the dual graph. Every minimum over an empty choice of summands is zero. The nonedge bounds are valid at these counts as well. In particular with one deletion, the other diagonal of its contact quadrilateral has two common contacts. Any nonedge with fewer than two common contacts and length at most $.97$ would have to cross a contact, contradicting [the crossing estimate](../caps/CROSSING.md).

[run.py](../matching/run.py) with `--low` invokes [check_first_passes](check_low.py) immediately after the third unrestricted pass and before any tests restricted to larger counts. For every active hull outside [the 109-element list](hulls.txt) both lower bounds must be strictly positive. This covers [3,586 hulls](early.txt). The check takes the maximum of the verified bounds for each count separately.

## One set of coefficients for 79 possible graphs

A remaining hull has just 79 positions, including the empty matching. For each of the 300 pairs outside $T$, tabulate its four residual minima for common-contact counts $0,1,2,\ge3$ as in [the two-deletion proof](../matching/POSITIONS.md#two-quadrilaterals). Square the adjacency matrix of $T$, then each of the 78 matrices obtained by deleting one edge. Use each resulting count to select the corresponding minimum for that position. All counts use the same coefficient arrays. For the empty matching use the 52 ordinary face prices. For one diagonal replace its two incident face prices by the corresponding marked values, with the angular, support and turn checks of [the matching calculation](../matching/README.md#interval-arithmetic). The marked and ordinary face indices are checked against the actual edge. The nonedge sums use 300 signed integers each of absolute value below $2^{53}$, so their magnitude is below $2^{62}$. Totals are computed as Python integers.

The [witness archive](bounds.npz) contains 108 shared coefficient sets and 68 individual ones. The first key field is the hull number. The second is $-2$ for the common test, $-1$ for an individual empty test and otherwise the zero-based rank of a deleted edge among the 78 lexicographic edges. The 108 shared fits use 125 Bernstein subintervals and a face tolerance of four millionths. Individual fits use 190 and one millionth, respectively. All signs are verified directly. The criterion for keeping a trial during search is irrelevant.

There are $109\cdot79=8611$ positions. [The verifier](check_low.py) exempts just the following 97 positions.

* Both empty cases on hulls 370 and 1235. These are exactly regular rows 40 and 221, by equality of the encoded graph words. Check them with [check40.py](../mixed/check40.py), [check221.py](../mixed/check221.py) and [the stationary comparison](../collar/README.md).
* All 78 single marks of hull 1235, verified by [the candidate-graph proof](../mixed/one/README.md) and its marked comparison.
* The 17 single marks covered by [the fixed one-mark witnesses](../near/one.py) and [the final binary tree](../narrow/README.md). The exemptions are recomputed by matching full adjacency with a distinguished edge. Equality of the computed keys supplies a relabelling preserving that edge. The prices and interval covers of the representatives are separate compulsory checks.

Every other position must have a positive bound among the shared and individual tests. [The recorded run](replay.txt) verifies all 8,514 inequalities, the least by 173,479 billionths. This completes the low-count branch. For $L\ge2$ use the same matching, fixed-count and spline arguments as the full proof.

## Reproduction

Run `python -B verify.py compact --jobs 12` from the reference directory. This is a separate complete route. It omits the dedicated short-graph census, the diagonal census, the extra single-mark repricing and the large initial single-mark passes. The previous classification files in the repository remain useful for cross-checks.

## A smaller last cover

The compact route also removes 539 ordinary leaf tests. [endgame.py](endgame.py) begins directly at the 59 full markings from the two-deletion and fixed-count proofs. For 56 markings it verifies the complete ordinary binary tree as in [the larger calculation](../finish/README.md).

For the other three markings, let $E$ be the 78 lexicographic edges of hull 1235. Fix its set $M$ of deleted edges and $D$ the twelve distinguished edges defined by [elist](../mixed/masks.py). Assign a bit to each member of $D\setminus M$. Both closed halves at $.815$ are allowed. A verified ordinary leaf cutting only some of these edges excludes every complete bit string extending its partial assignment. Likewise every assignment in [the terminal spline list](../finish/boxes.txt) is an obligation discharged by [the separate spline verifier](../closure/check.py). The compact proof reads their domains directly from the same function as that verifier. It never uses the old negative scores to make an exclusion.

For each partial assignment, include all its images under the supplied permutations preserving $M$. The checker converts the permutations to hull labels and checks bijectivity and preservation of the whole graph and $D$. It then represents the union by an integer with one bit per complete assignment. It requires the full mask of size 1,024, 1,024 and 512 respectively. The tests cover the original continuous intervals, including every choice at equality. They are valid without supposing that the competing point set has any nontrivial automorphism.

[The 2,254 ordinary tests](endgame.txt) are all strictly positive. Together with [165 positive spline tests](../closure/replay.txt) they suffice, without verifying the discarded leaves. The [selection indices](leaf-ids.txt) index the original leaf file in the repository. The compact package stores exactly these selected integer arrays in `shallow/reduced.npz` instead. Neither the selection algorithm nor minimality of the selected set is a premise. The program optionally regenerates the selection with `python -B shallow/endgame.py --select` in a full scratch checkout.
