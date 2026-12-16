# From specified deletions to the contact graph of the candidate

Assume stationarity and $E(Y)\le E(X)$, where $X$ is the [certified tetrahedral equilibrium](../local/README.md). If $Y$ is not congruent to $X$, its graph $H$ of chords through $.90$ is, after relabelling, the graph of $X$ **with two or three vertex-disjoint edges deleted**. The deleted edges can be chosen from a single twelve-element orbit. All the resulting quadrilaterals have disjoint vertex sets.

The theorem concerns a necessary graph condition. The coordinates of a competitor need not have the tetrahedral symmetry. Also, the deleted reference edges need not be the diagonals belonging to the actual triangulation of the hull of $Y$.

## Reaching complete assignments

1. The [77-contact theorem](../narrow/README.md) excludes a single deletion and proves congruence at 78 contacts. The [pentagon calculation](../fan2/README.md) leaves only quadrilateral deletions.
2. With two deletions, the [refinement of the pair list](../near/README.md) leaves 21 representatives. Use the maximum of the earlier and later bounds for each.
3. With at least three, first use the [degree reduction](../many/README.md) and [ordered deletion tests](../grouped/README.md). For the final twelve-edge orbit use the 15 nonpositive rows tagged 7 in [the ledger](../grouped/ledger.txt). For all the other orbits and hulls, the 68 nonpositive region identifiers have to agree exactly with [the list of prices](../grouped/prices.txt). Their [23 unexcluded positions](../grouped/positions.txt) specify the complete matching. The checker converts the last-orbit masks to the same edge numbering and checks that every retained mark has degree-six ends and degree-five opposite vertices. At this point 59 rows suffice in all, with two through four deletions.

## The last energy bounds

The [verifier](check_leaves.py) uses the [same face and nonedge inequalities](../matching/README.md) on a fixed set of two, three or four marks. If $L$ is the number of marks there are exactly $2L$ distinct incident triangles. Replace their prices by the corresponding long-edge prices. For each of the 300 other pairs outside the triangulation the two-step paths are counted in $H$ itself, after all $L$ deletions. The [price routine](../matching/isolated_check.py) checks exactly $156-2L$ directed contact incidences. Use the degree-24 integer coefficients, 230 nonedge subintervals and the face tolerance of one millionth, with the supporting-plane test on each marked triangle. The resulting integer $b$ certifies
$$
 E(Y)\ge U+10^{-9}b,\qquad U=310.491543.
$$

In [the archive](leaves.npz), a key starts with the hull index, $L$, and the $L$ indices in the 78 lexicographically sorted edges, padded by $-1$ up to four entries. Subsequent signed tokens use the column numbers in the **378** lexicographically sorted pairs. Token $s$ splits column $|s|-1$ at $.815$, using the lower interval for negative $s$. Trailing zeros are padding. Each cut must be on an unmarked edge, and the [coverage test](../single/windows.py) checks both children of the same cut at every internal vertex. The minimum over all leaves of a position, including negative values, is retained in [scores.txt](scores.txt). These coefficients are fixed and there is no numerical fitting in this replay.

[remaining.py](../remaining.py) takes the maximum of the certified bounds on each position and drops a position only with a strictly positive bound. [The resulting file](../remaining.txt) lists the hull, $L$, $b$ and all $L$ deleted indices. The hull is a zero-based line index in [hulls.xz](../residual/hulls.xz). The 78-edge list and its indices are also zero-based. The remaining rows are necessary cases, with no assertion of realizability.

## Transport to a common reference graph

[transport.py](../transport.py) recovers the 78-edge graph $T_X$ from the enclosed coordinates of $X$ using $x_i\cdot x_j>119/200$. The [candidate check](../local/candidate.py) proves a strict distance gap around the threshold. In the candidate numbering let $C=\{0,1,2,3\}$ be the central tetrahedral orbit. The edges of $T_X$ with degree-six ends and two degree-five opposite vertices form four stars, one at each point of $C$. They have three leaves each and their twelve leaves partition labels 4 through 15. For each star, the opposite pairs are the three pairs on a triple of vertices of degree five. Those four triples partition labels 16 through 27. The code checks every incidence.

Delete one edge at each of two or three distinct star centres. Search these possibilities for an isomorphism to $H$. For each retained row the checker verifies a permutation of all 28 labels and equality of the **entire** edge sets after relabelling. The [templates](../templates.txt) give the missing reference pairs. [transport.txt](../transport.txt) gives the zero-based data row in the remaining list, the template number, the flip bits in template order and the images of vertices 0 through 27. A zero uses the candidate diagonal and a one uses its opposite pair. The checker compares the actual missing diagonals with this list and verifies all four boundary contacts. Each affected quadrilateral uses the centre, one leaf and two members of that centre's triple. Distinct affected centres give vertex-disjoint quadrilaterals. In particular every vertex of a quadrilateral has degree five in $H$. Exactly $12+2L$ vertices have degree five and $16-2L$ have degree six in $H$.

To compare graphs the checker partitions the vertices by the numbers of incident edges of each colour to each existing part, repeatedly in a fixed order. If a part of size greater than one remains, distinguish each of its members in turn and recurse. Compare the minimum full adjacency tuple at discrete partitions. Each isomorphism carries the refinement and branches bijectively to those of the other graph. Equal tuples supply an explicit isomorphism. The one-colour test groups contact graphs, and the second colour records actual deleted edges when counting marked triangulations. The final transport test also checks the permutation directly.

Use the actual triangulation in any further argument that requires supporting planes. The transport is useful for inequalities in a common coordinate system and for any estimate using only $H$.

## Replay

After the preceding stages, from the project root run

~~~sh
python -B finish/check_leaves.py 10
python -B remaining.py
python -B transport.py
~~~

See the [interval checks](replay.txt), [intersection](../logs/remaining.txt) and [graph comparison](../logs/transport.txt).
