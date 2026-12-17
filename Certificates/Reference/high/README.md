# An exhaustive catalogue on the full hull domain

Consider any global minimizer or any stationary configuration of unordered energy $E\le E(X)$ on 28 unit vectors. As before $T$ is a triangulation of the actual convex hull. Put $f=n_4$ and $b=n_7$. **Every such triangulation has at most three fours and at most three sevens.** Its complete adjacency occurs, up to relabelling, in [3,695 records](reduced.xz). The original [4,702 records](../residual/hulls.xz) provide a convenient fixed indexing for parallel calculations.

This closes the gap in the previous hull enumeration. The catalogue overestimates the possible maps. Its entries still require continuous energy bounds.

## Two degree pairs by one inequality each

Use [the full-width link restrictions](../profiles87/LINK.md) with the [degree-eight exclusion](../valence/README.md). At most one four is handled by the [wide catalogue](../pending/README.md) for all numbers of sevens. For at least two fours, the code reads the restrictions directly from the 751-row link table. The six remaining profiles with at least four sevens exclude pentagons, so each face has at most one long side. Use the same [link sectors](../profiles87/LINK.md) and pairwise transfers $T_{ab}$, adding an independent transfer on each long edge. For labels $a<b$ of the two opposite vertices, let $\psi_{ab}$ be the quadratic with the three supplied Bernstein coefficients on $[.90,1.092]$. Reverse its sign on exchanging labels and set $\psi_{aa}=0$. A long edge uses $T_{ab}(r)+\psi_{ab}(r)$ in the face inequality. Both contributions cancel on summation. The freedom to use different functions above and below .90 follows from using the very same chord on the two sides. There is no need for continuity across the threshold.

The [shared verifier](../profiles87/one.py) checks this option for [the first](d35.json) and [second](d54.json) tables. Include the maximum absolute second derivative of the added transfers when interpolating on a long side. Discard boxes whose long side starts at 1.078 or higher using [the cofacial bound](../long/README.md). As in the previous proof, the data use scale $10^{13}$ and the angular and signed turn estimates use [dyadic interpolation](../incidence/BOXES.md). There are 49 groups per table.

| $(f,b)$ | Allowances per short face and per marked face, in millionths | Minimum verified surplus over 310.491543 for $0\le L\le9$ |
|---|---|---:|
| $(3,5)$ | 8 and 102 | .0000803442173 |
| $(5,4)$ | 25 and 200 | .0021314266894 |

The [log](prices.txt) verifies both rows. Neither profile needs map generation. The optional [LP search](coupled.py) and [rounding](pack.py) are independent of these checks. The two fitting commands use arguments `3 5` and `5 4` from a scratch directory with the source tree intact. The different support cutoffs in the searches enlarge the sampling domain and have no role in the interval proof.

## The other four degree pairs

Use the full-width [two-ring disk construction](../disk/README.md) with the [three existing price tables](../residual/README.md#1-the-full-chord-interval). There are 18 possible root words in each profile. The choice of the root uses only the degrees and the separator bounds. [run.py](run.py) enumerates the words up to rotation and reversal and passes them separately to the same executable. A process with a specified root only explores that word. This partitions the very same loops as the unrestricted program.

| $(f,b)$ | Recursive calls | Terminal visits | Unresolved after initial prices | After 8,192 label starts |
|---|---:|---:|---:|---:|
| $(2,4)$ | 3,187,993,399 | 44,828,564 | 158 | 0 |
| $(2,5)$ | 5,886,429,034 | 52,972,729 | 0 | 0 |
| $(3,4)$ | 6,127,370,039 | 181,985,391 | 73 | 2 |
| $(4,4)$ | 7,475,198,047 | 333,738,659 | 7 | 0 |

Terminal visits include repeated representations and visits rejected in the final checks. The [stage log](census.txt) uses individual root runs for $(2,4)$ and all roots in one process per profile for the other three rows.

For the last two records, keep the same harmonics, angle multipliers, splines and transfers as [table 3](../sieve/table3.json). Raise the lower price by .000025 for each of the 165 states except indices 21, 35, 53 and 59 in zero-based order. Verify [the resulting table](tight.json) on the **whole** previous side interval $[.562,1.092]$ by [the ordinary interval verifier](../sieve/verify.py). The [484,485-box calculation](tight.txt) succeeds. Each remaining record is excluded by a new assignment of labels using this one table. No comparison of isomorphism classes is necessary.

Thus the 4,702 rows from the other profiles cover every possible $T$. [tighten.py](tighten.py) reuses the strengthened table with 2,048 starts on all these rows. The [replay](reduced.txt) leaves 3,695 rows in the same format as the earlier catalogue. For each retained word keep the larger of the two certified surplus bounds. The least resulting integer is $-773214730$, giving the strict global lower bound $310.414221527$ before any further refinement.

## Replay

After verifying the full-width catalogue, link restrictions and degree-eight exclusion, run these two commands. The [compact route](../shallow/README.md) makes these dependencies explicit.

~~~sh
python -B high/run.py 3
python -B high/tighten.py
~~~

Changing the number of workers only changes the scheduling. The disk search uses the same labelled inequalities and trust assumptions as the earlier catalogue.
