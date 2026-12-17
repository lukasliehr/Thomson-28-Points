# From specified deletions to the contact graph of the candidate

Assume stationarity and $E(Y)\le E(X)$, where $X$ is the [certified tetrahedral equilibrium](../local/README.md). If $Y$ is not congruent to $X$, its graph $H$ of chords through $.90$ is, after relabelling, the graph of $X$ **with two or three vertex-disjoint edges deleted**. The deleted edges can be chosen from a single twelve-element orbit. All the resulting quadrilaterals have disjoint vertex sets.

**The convex hull of every global minimizer is simplicial and has the graph of the candidate.** The conclusion concerns the combinatorial structure. It leaves the coordinates, symmetry and metric uniqueness to be determined.

## Reaching complete assignments

1. The [77-contact theorem](../narrow/README.md) excludes a single deletion and proves congruence at 78 contacts. The [pentagon calculation](../fan2/README.md) leaves only quadrilateral deletions.
2. With two deletions, the [refinement of the pair list](../near/README.md) leaves 21 representatives. Use the maximum of the earlier and later bounds for each.
3. With at least three, first use the [degree reduction](../many/README.md) and [ordered deletion tests](../grouped/README.md). For the final twelve-edge orbit use the 15 nonpositive rows tagged 7 in [the ledger](../grouped/ledger.txt). For all the other orbits and hulls, the 68 nonpositive region identifiers have to agree exactly with [the list of prices](../grouped/prices.txt). Their [23 unexcluded positions](../grouped/positions.txt) specify the complete matching. The checker converts the last-orbit masks to the same edge numbering and checks that every retained mark has degree-six ends and degree-five opposite vertices. At this point 59 rows suffice in all, with two through four deletions.

## The last energy bounds

The [verifier](check_leaves.py) uses the [same face and nonedge inequalities](../matching/README.md) on a fixed set of two, three or four marks. If $L$ is the number of marks there are exactly $2L$ distinct incident triangles. Replace their prices by the corresponding long-edge prices. For each of the 300 other pairs outside the triangulation the two-step paths are counted in $H$ itself, after all $L$ deletions. The [price routine](../matching/isolated_check.py) checks exactly $156-2L$ directed contact incidences. Use the degree-24 integer coefficients, 230 nonedge subintervals and the face tolerance of one millionth, with the supporting-plane test on each marked triangle. The resulting integer $b$ certifies
$$
 E(Y)\ge U+10^{-9}b,\qquad U=310.491543.
$$

In [the archive](leaves.npz), a key starts with the hull index, $L$, and the $L$ indices in the 78 lexicographically sorted edges, padded by $-1$ up to four entries. The remaining nonzero integers describe a path of binary cuts. Trailing zeros are padding. For token $s$, divide $|s|-1=378j+e$ with $0\le e<378$. Edge $e$ is a column in the 378 lexicographically sorted pairs. Start at grid interval $[0,2048]$ on that side. The splitting index is 1536 for $j=0$, 1792 for $j=1$ and $j-2$ otherwise. It must lie strictly inside the current interval. A negative token keeps the lower half of the split and a positive token the upper. The intervals include the split point. A short edge uses the affine grid from $.56$ to $.90$ and a marked one the grid from $.90$ to $1.078$. The first two indices on a short edge correspond to $.815$ and $.8575$. The [coverage test](../single/windows.py) checks both children at every internal vertex. The [kernel](../matching/kernel.py) applies cuts on marked sides to the replacement prices, which are the only prices used there.

For each position take the minimum over all its leaves, including any negative bounds, as recorded in [scores.txt](scores.txt). The archive was reduced by orthogonalizing factor rows, omitting small components and rounding. Each resulting integer array is a fresh proposal and is verified directly. No assumption on the accuracy of the compression, or on how the original proposals were obtained, is necessary.

[remaining.py](../remaining.py) takes the maximum of the certified bounds on each position and drops a position only with a strictly positive bound. [The resulting file](../remaining.txt) lists the hull, $L$, $b$ and all $L$ deleted indices. The hull is a zero-based line index in [hulls.xz](../residual/hulls.xz). The 78-edge list and its indices are also zero-based. These rows are the inputs to the last comparison. The [spline calculation](../closure/README.md) excludes all of them.

## Transport to a common reference graph

[transport.py](../transport.py) recovers the 78-edge graph $T_X$ from the enclosed coordinates of $X$ using $x_i\cdot x_j>119/200$. The [candidate check](../local/candidate.py) proves a strict distance gap around the threshold. In the candidate numbering let $C=\{0,1,2,3\}$ be the central tetrahedral orbit. The edges of $T_X$ with degree-six ends and two degree-five opposite vertices form four stars, one at each point of $C$. They have three leaves each and their twelve leaves partition labels 4 through 15. For each star, the opposite pairs are the three pairs on a triple of vertices of degree five. Those four triples partition labels 16 through 27. The code checks every incidence.

The [three templates](../templates.txt) all use subsets of the four edges $(0,7),(1,15),(2,11),(3,4)$. For every retained row, [transport.txt](../transport.txt) gives the zero-based data row in the remaining list, the template number, the flip bits in template order and the images of vertices 0 through 27. The checker verifies a permutation of all 28 labels and equality of both the contact set and the entire hull edge set with the specified reference graphs. All flip bits are zero. The actual missing diagonals are exactly the missing reference pairs. The four sides of each affected quadrilateral are contacts. Each such face uses the centre, one leaf and two members of that centre's triple. Distinct affected centres give vertex-disjoint quadrilaterals. Every vertex of a quadrilateral has degree five in $H$. Exactly $12+2L$ vertices have degree five and $16-2L$ have degree six in $H$.

To compare graphs the checker partitions the vertices by the numbers of incident edges of each colour to each existing part, repeatedly in a fixed order. If a part of size greater than one remains, distinguish each of its members in turn and recurse. Compare the minimum full adjacency tuple at discrete partitions. Each isomorphism carries the refinement and branches bijectively to those of the other graph. Equal tuples supply an explicit isomorphism. The one-colour test groups contact graphs, and the second colour records actual deleted edges when counting marked triangulations. The final transport test also checks the permutation directly.

## Why a flat diagonal is impossible

A triangulation of the actual convex hull was arbitrary throughout the global reduction. If a facet has more than three vertices, choose an interior diagonal in its triangulation. This diagonal must be missing from $H$ because every contact is an exposed edge. The two triangles incident to it form a convex quadrilateral in the facet. Indeed all facet vertices lie on a circle. Flip just this diagonal, obtaining another triangulation of the same hull. But the [graph check](../transport.py) tests all twelve such single-edge replacements in $T_X$ and verifies that none is isomorphic to $T_X$. This contradicts the conclusion for the second triangulation. A configuration congruent to $X$ already has 78 exposed edges. Thus every minimizer has 52 triangular facets.

## Remaining intervals

[open.txt](open.txt) keeps precisely the leaves with a nonpositive bound. The [box check](boxes.py) transports the signs to a fixed order on the twelve reference edges. Every remaining ordinary edge in this orbit is split at $.815$. In [boxes.txt](boxes.txt) the first field is the zero-based row of [remaining.txt](../remaining.txt), followed by the lower bound in billionths of $E-U$. Under the labelled chords in the header, M indicates a missing contact, 0 denotes $[.562,.815]$ and 1 denotes $[.815,.90]$. A missing contact lies in $(.90,1.078)$. All other reference edges lie in $[.562,.90]$. The [spline calculation](../closure/README.md) excludes these boxes. The [four-fan identity](STARS.md) is an optional additional reduction.

With this labelling a noncongruent stationary competitor must also have $D>.4657$ and $G>2$ by the [orbit comparison](../collar/README.md#a-comparison-allowing-all-twelve-edges-of-the-longest-orbit). For the pair $(0,7),(3,4)$ a cyclic shift of the candidate coordinates takes the exceptions to $(0,9),(1,8)$. The code verifies the shift on the whole reference graph. In those labels the [four-exception test](../collar/README.md#a-marked-member-of-the-longest-edge-orbit) requires $D>.500$ and $G>2.300$. Its nonedge lower limit $.903$ applies because the entire reference graph is the actual triangulation.

## Symmetry with the marked edges fixed

Each of the three positions has two or three exceptional edges. Thus there are $2^{10},2^{10},2^9$ possible low and high assignments. A box can be wholly excluded by a price on a prefix. In the retained boxes all ordinary orbit edges have been cut, as the checker verifies. There are 127, 54 and 38 assignments with nonpositive bounds.

Use the twelve permutations given by cyclic coordinate shifts followed by sign changes of product one. The verifier checks the entire reference edge set, the action on the twelve columns, the identity and closure under composition. Retain the subgroup preserving the set of missing contacts. It has order 1, 2 and 3, respectively. If any image of an assignment is absent from the open list, the original assignment is excluded. Indeed the relabelled stationary competitor would satisfy the same hull constraints and the already excluded assignment. Both sides include the common boundary. Otherwise the **maximum** over all bounds on the orbit is a valid lower bound. Keep the lexicographically first image. No symmetry of the configuration is assumed.

| Row | Open before relabelling | All images open | Representatives | Lower bound after relabelling |
|---:|---:|---:|---:|---:|
| 0 | 127 | 127 | 127 | 310.487354208 |
| 1 | 54 | 47 | 25 | 310.488388199 |
| 2 | 38 | 35 | 13 | 310.488148924 |

The [165 representatives](boxes.txt) give two further constraints. Counting M and 1 together gives at least three and at most eight. Assign all ties to the lower side for the lower count and to the higher side for the upper count. Thus among the twelve reference spokes at least three exceed $.815$ and at most eight are at least $.815$. At any centre with a missing contact, at most one other spoke has length at least $.815$. With three missing contacts, the three affected centres together have at most one further spoke of that length. The [checker](boxes.py) tests these claims on all representatives.

## Replay

After the preceding stages, from the reference directory run

~~~sh
python -B finish/check_leaves.py 16
python -B remaining.py
python -B transport.py
python -B finish/boxes.py
python -B collar/verify.py --orbit
~~~

See the [interval checks](replay.txt), [intersection](../logs/remaining.txt), [graph comparison](../logs/transport.txt), [symmetry reduction](boxes-run.txt) and [orbit comparison](../collar/orbit.txt).
