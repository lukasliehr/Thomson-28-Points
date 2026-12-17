# All choices of missing diagonals in one graph inequality

Let $Y$ be stationary with $E(Y)\le E(X)<U=310.491543$. Suppose the graph of chords through $.90$ has $L\ge2$ quadrilaterals and no pentagon. Use the [global hull cover](../high/README.md), [geometric bounds](../long/README.md) and [incidence results](../incidence/README.md). In this branch $L$ is also the number of hull edges longer than $.90$, and $L\le9$.

**Result.** In any actual triangulation of the hull, $n_4\le1$ and $n_7\le2$. The [table of surviving counts](quads.txt) has 191 possible triangulations and 1,001 hull/count combinations. Each row gives the zero-based index in [the original hull catalogue](../residual/hulls.xz), the numbers of fours and sevens, and the still possible values of $L$, one digit per count. No claim of realizability is made. For $2\le L\le6$ we obtain
$$
 E-U\ge-50575\cdot10^{-6}.
$$

## The replacement formula

All long edges in the triangulation $T$ are exactly the missing diagonals $M$. By [the polygon argument](../incidence/GEOMETRY.md) **their dual edges form a matching**. In particular no face of $T$ is changed twice. Use a single choice of labelled harmonic factors, vertex angle multipliers and transfer polynomials as in [the one-diagonal calculation](../single/README.md). Each face needs at most four lower prices. Write $a_f$ for the all-short price and $a_{f,e}$ for its price if side $e$ is long. A long side lies in $[.90,1.078]$. The two incident faces are restricted by the supporting-plane test. They have opposite polynomial transfers and the same nonnegative signed-turn multiplier, allowed to depend on the edge.

The sum of the actual face contributions is bounded below by
$$
 \sum_f a_f+\sum_{e=fg\in M}\left((a_{f,e}-a_f)+(a_{g,e}-a_g)\right).
$$
Here $e=fg$ means $f,g$ are the incident faces. Each subtraction cancels a previous price exactly. This is valid for any independently verified lower prices, with no error estimate on a difference of two minima.

## Changing the nonedge intervals

For a nonedge $ij$ of $T$, let $k$ count the common neighbors of $i,j$ in $T$. Abbreviate $a=1-1.078^2/2$, $c=1-.90^2/2$, $b=1-.562^2/2$. For the first bound, the inner product of $i,j$ is at least $2ka^2/(1+(k-1)b)-1$ by [Cauchy–Schwarz](../sieve/README.md#pair-factors-and-angles). At $k=0$ use $-1$. The lower chord limits for $k=0,1,\ge2$ are $1.16,.97,.903$. Indeed the number of common contacts cannot exceed $k$. With at most one common contact the [crossing argument](../caps/CROSSING.md) applies because there is no pentagon. There is also [a common contact through 1.16](../long/README.md). In a cell with $j_0$ guaranteed common contacts, take the maximum of the first inner product bound and the bound using $j_0,c$ instead of $k,a$.

The second bound tracks how the intervals change. Let $m$ count long edges among the $2k$ legs of the common-neighbor paths. The number of intact paths lies between $\max(0,k-m)$ and $k-\lceil m/2\rceil$. Use the latter in the lower chord test and the former in the contact Cauchy–Schwarz test. A further lower bound on the inner product for $k>0$ is
$$
 \frac{((2k-m)c+ma)^2}{2k(1+(k-1)b)}-1.
$$
This follows by pairing the sum of the endpoints with the sum of all $k$ intermediate vectors. The numerator uses the actual number of long legs.

Use the [univariate Bernstein calculation](../maps/README.md) on each resulting interval to obtain residual prices $b_m$. Set $s=\min(0,\min_{m>0}(b_m-b_0)/m)$, rounded down in the integer representation. Then $b_0+ms\le b_m$. Add $b_0$ to the base and $s$ to the cost of each of the $2k$ legs if selected. This gives another affine inequality for every matching. Take the stronger of the two bounds **after** minimizing each over placements. The restricted cells for the special hulls only need the first test.

## Eliminate the discrete choices

Let $C$ be the base including the full unmarked sum, and $d_e$ the two face replacements plus any nonedge charge. All prices are for $E-U$. Denote by $s_L(v)$ the sum of the $L$ smallest values of a list. For any $w_f\le0$,

$$
 E-U\ge C+\max\left(s_L(d),\quad
    \sum_f w_f+s_L\big((d_e-w_f-w_g)_{e=fg}\big)\right).
$$

For the second inequality, add back the weights at every matched endpoint. The endpoints are all distinct, so the sum of their nonpositive weights is at least the sum over all faces. Either relaxed sum permits selection without testing compatibility. Both are lower bounds. The choice of $w_f$ in [proof.py](proof.py) uses a signed constant transfer on long edges and a common shift $-\lambda$ per changed face. Add back $2L\lambda$ after pricing the shifted costs. The constant transfers cancel on each selected edge. A forced set of deletions is charged explicitly, its incident faces and every conflicting edge removed, and the same rule used on the remaining count.

In particular the bound requires only 52 ordinary and 156 marked triangle prices per choice of coefficients, irrespective of how many matchings are possible. The [numerical fitter](fit.cpp) seeks prices useful across many placements. Its soft minima and its stopping rules are untrusted.

## Interval arithmetic

The [integer kernel](fast.cpp) uses the [same scalar tables](../single/batch.py), [angle evaluations](../maps/angles.cpp), [turn and support tests](../mixed/one/longface.cpp) and [fixed-point error bounds](../single/README.md#checking-all-prices). The following details are specific to this stage.

* Nonedge prices are rounded down in units $2^{-40}$, then converted to units $2^{-56}$ for addition to the face terms. The two-harmonic-factor product, coefficient remainder and sign correction use the same integer bounds as before. Sums over different nonedges and matching weights use Python integers.
* On an exceptional face the long interval has width .178 and the other two have width .34. Keep separate upper bounds on the three pure second derivatives. On a box of $n$ grid steps per axis deduct $\sum_i C_i(n\Delta_i/2048)^2/8$, with $\Delta_i$ the respective widths and $C_i$ the upper bounds. The determinant floors .25 on an ordinary box and .18 on a retained exceptional box still suffice. If the full box proves a higher floor of .26, .30, .34, .38, .42, .46, .50 or .54, [kernel.py](kernel.py) uses that value instead in the [angular curvature estimate](../maps/README.md#rigor-of-face-minima). The test encloses $1+2t_0t_1t_2-\sum t_i^2$ from below by multiplying lower endpoints and subtracting upper squares, with all products positive and $t_i$ rounded outward in units $2^{-18}$.
* Turn multipliers $\kappa_e$ in $-\kappa_e(r-.89)\cos\theta$ can be specified in units $1/16384$ through 2. Split the coefficient into quarters and the remaining part of a quarter. Evaluate both corrections with downward division. The remainder numerator is bounded by $4096\cdot2^{19}\cdot2^{44}\cdot2^{44}$ and fits signed 128 bits. The curvature cost uses the next whole quarter, which is safe by the earlier turn proof. With each curvature in tenths at most 20,000, the total is at most 60,000, as in the earlier signed 64-bit bound.
* In the subdivision the trial value only controls the stopping depth. Every accepted box contributes its corner minimum less the full interpolation loss. No trial value can prove a rejection. The final floor in millionths uses the lower endpoint of an Arb enclosure.

## Special cells and final reduction

The three passes start with 4,702 hulls, then apply the tightened full-interval table and focus on 1,863 and 441 rows successively. Every fit is checked again by integer inequalities. The number remaining at [the third pass](results.txt) is 313.

[Special witnesses](special.npz) improve the lower bound on the weakest hulls. Eleven rows use unconditioned bounds. For row 1235 the [orbit checker](orbit.py) matches the complete adjacency of regular row 221. Order the seven edge orbits as in the [one-edge proof](../mixed/one/README.md). Relabel the first orbit meeting $M$ so one representative is a forced deletion. All earlier orbits are short. The code checks preservation of the remaining sets under the group permutations. This uses graph automorphisms without assuming geometric symmetry. For a first deletion in the final orbit and $2\le L\le6$, [double.py](double.py) also enumerates subsets of those twelve edges. Choose a relabelling putting a deletion at index zero and group by the index of the second deletion. Keep these two forced edges and the **union** of the edge sets in each group. This supplies eleven more cells. [special.py](special.py) uses the minimum over the cells covering each count and the maximum with the earlier bound. The [result](special.txt) together with the other hulls gives the stated uniform bound in millionths.

Twelve of the 313 hulls have two fours. [fours.py](fours.py) checks [fourteen fixed witnesses](turns.npz) with individual turn multipliers. On rows 4211 and 4543 split according to whether the side at column 377 or 78 respectively is deleted, using both possibilities. Each other row requires just one witness. All these hulls are [excluded](turns.txt). A final [variable-turn pass](turncheck.txt) on the other 301 rows gives [quads.txt](quads.txt).

## Replay

After [the preceding graph checks](../high/README.md), use a directory for the proposals if the fixed pentagon calculation is to follow.

~~~sh
python -B matching/run.py 6 --out tmp/match
python -B fan/finish.py tmp/match 3
~~~

The omitted `--out` option makes the matching work directory temporary. The stored arrays are only needed for the special cases and the twelve two-four hulls. The other proposals are regenerated. The kept lists never authorize exclusions by themselves. A changed proposal on a different architecture can fail the replay, in which case every unverified case needs to be retained or retried.

## Pair information and replay records

The [position calculation](POSITIONS.md) retains the full affine dependence on individual deletions, incorporates the nine incidence inequalities and propagates incompatible pairs. Its additional charge rows are collected during the matching passes. The [independent repeat](../logs/projection.txt) checks them against the same 191 inputs. At two quadrilaterals it is then affordable to use the exact contact graph of each surviving placement.

[The matching replay](../logs/matching.txt) regenerated the four batches using 12 workers. The [comparison](../logs/reproduce.txt) found identical proposals in two runs. The extra pair calculations, supplement checks and compatibility calculation were also checked by stage. To include every follow-up in order, use `python -B verify.py current --jobs 3` at the reference directory.

The checked spectral factors, angle weights and transfer coefficients for the small special cases are stored as integers. For discovery, [trial.py](trial.py) builds the common search library. [orbit.py](orbit.py) and [double.py](double.py) construct the two levels of orbit trials. [adapt.py](adapt.py) shows the extension by separate turn multipliers. The stored per-edge turns are checked independently of which optimizer found them. Python assertions must remain enabled for all replays.
