# From five triangulations to specified contact graphs

Let $Y$ be stationary, with $E(Y)\le E(X)<U=310.491543$. Suppose there are $L\ge3$ nontriangular contact faces. [Pentagons are excluded](../fan2/README.md), so these faces are quadrilaterals and $L$ is the number of deleted diagonals. The [simultaneous calculation](../many/README.md) leaves 35 pairs $(T,L)$ with $3\le L\le9$. We use the same pricing inequality and integer kernel, but exploit the order and number of the deletions.

**Result at this stage.** Only $L=3,4$ need further work. Every case left specifies all deleted edges of a triangulation $T$. Of the 38 remaining rows, 19 have hull 370, four have hull 870, and 15 have the candidate hull 1235. Thirty rows have three deletions and eight have four. The [final interval checks](../finish/) continue from these positions and the two-deletion list.

## First deletion and propagation

An index in a set of deletions is the rank of the pair among the 78 lexicographically sorted edges, starting at zero. For any total order on these edges, every nonempty set has exactly one first member. Force this member and declare all its predecessors short. On hulls 365, 370, 870 and 1352, [priority.py](priority.py) uses the degrees at the edge and the previous two-deletion scores to put difficult marks late. Only the fact that the order is a permutation is needed. By the time an expensive deletion is made compulsory, many other deletions have become impossible.

Use [the domain calculation](../many/domain.py) after every restriction. If $s$ deletions are forced and $r=L-s$ are still needed, remove every option incompatible with any forced edge or known short. Iteratively remove options with fewer than $r-1$ remaining compatible partners. Every actual solution survives this operation, since the $r$ actual choices form a clique of the necessary pair relation. A count is impossible if the forced choices conflict, $r<0$ or fewer than $r$ choices remain. At $r=0$ the optional set is empty. The proof may use the union of the surviving options for different counts to bound the nonedges. It uses each count's own set for choosing the remaining face replacements.

[The extra splits](counts.py) in a single count are binary decisions to delete or retain an eligible edge. In the case of hull 365 with first edge 55 at $L=3$, the only two further options are 5 and 70, so both must be long. Edge 37 was already short and is split at $.815$ with both sides checked. When a second or third deletion is used, the same first-member construction applies to the remaining options. The checker verifies that the order includes all options for every count being refined.

## A signed price at a fixed count

For each optional deletion $e$ let $d_{e,f}$ be its directed change at incident face $f$, in the units of the [matching proof](../matching/README.md). Exactly $2L$ directed changes are used, including the forced ones. Subtract an arbitrary common $\lambda$ from every directed change and add $2L\lambda$ outside the sum. The identity is exact even when $\lambda<0$. A constant transfer of opposite signs at the two ends of a dual edge also cancels.

For $w_f\le0$ on the unoccupied faces and $r$ further deletions, a lower bound for the optional contribution is
$$
 \sum_f w_f+s_r\!\left(\left(
    d_{e,f}+d_{e,g}-2\lambda-w_f-w_g
 \right)_{e=fg}\right),
$$
where $s_r$ sums the $r$ least entries. Indeed the selected dual edges have distinct endpoints. The verifier may maximize this bound with its version using $w=0$. Each set of coefficients therefore proves an inequality at **every** count, even if it was fitted for just one count. The [numerical search](linear.cpp) uses a single signed variable for $\lambda$ when targeting a count. The [independent verifier](../many/lower.py) reconstructs the true integer constant and charges at each count. Repricing with several fits uses the maximum of the resulting lower bounds.

## The candidate triangulation

Here the [orbit calculation](../matching/orbit.py) orders the seven edge orbits. Relabel a first missing edge in the first orbit meeting the deletion set to its representative and exclude all earlier orbits. The checker compares the full adjacency with row 1235. This uses graph automorphisms, with no assumed symmetry of a competitor.

* In orbits 0 through 4 use the representative directly. In orbit 5 force a second deletion by the first-member rule.
* If only the last twelve-edge orbit is used, first select any three deletions. The verified permutations of the twelve positions give 21 representative triples. Each associated inequality covers all supersets consistent with the restrictions.
* For every subset of size 3 through 9, each triple in that subset can be transported to its representative. Use the **maximum** of all the corresponding bounds. Relabellings can differ between these comparisons. In every labelling, all the necessary compatibility tests on that labelled hull hold. The checker runs through all subsets up to the supplied permutations, giving 350 classes. Exactly 121 need individual checks, which declare the entire subset to be long and every other edge short.

## Reading the results

[The first replay](counts.txt) starts from 344 cells, with 340 additional numerical trials selected by [the plan](plan.txt). It also includes nine binary decisions, 259 further first-deletion positions and the orbit calculations. [ledger.txt](ledger.txt) gives the hull, orbit identifier, position identifier, $L$ and a lower bound in billionths of $E-U$. Orbit $-1$ uses the first edge, orbits 0 through 4 use identifier zero, and orbit 5 uses the rank of the second deletion in the ordered list after the representative. Orbit 6 contains the 21 triple tests. Orbit 7 replaces these for reporting, with the bit mask of the actual subset in [spoke order](../mixed/masks.py). [summary.txt](summary.txt) collects the results and compares with the simultaneous parent bound.

The 68 still open regions outside orbit 7 are precisely [follow.txt](follow.txt). In [terminal.py](terminal.py), fix $L$ and repeat the first-member rule. When the number of available options equals the remaining number required, all options are forced. With the full set determined, the checker uses the actual contact graph for nonedges. [The second replay](terminal.txt) uses 661, 129 and 10 tests at successive depths. A positive score closes every completion at that node. Each unresolved terminal record in [positions.txt](positions.txt) gives the complete set of $L$ deletions. The [region minima](prices.txt) cover all completions. A region with no admissible assignments can be given any positive bound. [remaining.py](../remaining.py) combines these results with the 15 unresolved orbit-7 subsets and checks all joins.

The numerical seed matrices are regenerated from the matching proposals and never used as mathematical assumptions. To repeat the two stages after the matching and many-quadrilateral calculations, run

~~~sh
python -B grouped/counts.py tmp/match 14
python -B grouped/terminal.py tmp/match 14
~~~
