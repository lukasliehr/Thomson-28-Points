# Which edges can be long together?

This calculation uses the [matching inequalities](README.md) on the 191 hulls in [quads.txt](quads.txt), so $2\le L\le9$ and no contact face is a pentagon. Its result before the extra tests at $L=2$ is [allowed.xz](allowed.xz). This reduces 1,001 hull/count combinations to 986 on 181 hulls and constrains which pairs of edges can occur in the same matching.

## An affine price for a whole matching

For each of four sets of verified coefficients there are two nonedge bounds. Retain the constant and all 78 changes instead of summing the cheapest changes immediately. These eight inequalities have the form
$$
 10^9(E-U)\ge c_r+\sum_{e\in M}d_{re}.
$$
[proof.py](proof.py) rounds each summand down independently. The uniform offset used in the previous minimization is undone and the two signed transfers on a common side cancel. The two versions for a given fit may coincide. The four passes supply these prices in memory for the final test. An [independent repeat](../logs/projection.txt) regenerated all 1,528 inequalities together with their angular bounds.

There are nine more inequalities from the [role calculation](../incidence/README.md#coupling-counts-around-vertices). At vertex $v$ let $k_v$ count incident long edges and $a_v$ count triangles at $v$ having a long opposite side. With no pentagon these are the two kinds of incidences at a quadrilateral. In particular $k_v+a_v\le L$. For a given degree, enumerate the local states already used in that calculation, setting both pentagon counts to zero. At fixed $L$ one obtains
$$
 10^9(E-U)\ge B_j+\sum_v P_{j,d_v}(k_v,a_v).
$$
Move the value at $(0,0)$ into $B_j$ once per vertex before flooring each term separately. The conversion from $2\cdot10^{13}$ units divides by 20,000. These bounds use all the geometric restrictions needed by their original verifiers.

## Combine all seventeen bounds with integer weights

Pick nonnegative weights $w_r,y_j$ on the two families, with positive total. For arbitrary signed prices $p_v,q_v$ put
$$
 m_v=\min_{k,a}\left(\sum_j y_jP_{j,d_v}(k,a)-p_vk-q_va\right).
$$
Give each triangular face a price $\mu_f\ge0$. If edge $e=uv$ has incident faces $f,h$ with opposite vertices $x,z$, set
$$
 C=\sum_r w_r c_r+\sum_j y_j B_j+\sum_v m_v-\sum_f\mu_f,
 \qquad
 D_e=\sum_r w_r d_{re}+p_u+p_v+q_x+q_z+\mu_f+\mu_h.
$$
Any competitor under $U$ satisfies $C+\sum_{e\in M}D_e\le0$. Indeed the incident $p$ and opposite $q$ sums restore the two local counts. Each face can receive its price back at most once. The result remains valid independently of how the weights were found.

[project.py](project.py) checks [one row of integer weights per hull and count](duals.xz), in file order and in increasing count order. Divide the resulting constant and edge coefficients by the positive weight sum with floors. This gives a ninth necessary affine inequality alongside the original eight. Only the optional discovery step uses a numerical linear program.

## Pair compatibility

Start with pairs of distinct edges having no common triangular face. Also forbid two deletions at a four, since the contact degree is at least three. In a valid size-$L$ matching containing $e,e'$, the other $L-2$ deletions must all be permitted partners of **both**. If their common list is too short, delete the pair. For each of the nine affine tests, add the two forced prices to the constant and the $L-2$ least prices in that common list. A strictly positive result also deletes the pair.

Induction preserves every pair of every valid matching throughout [the iteration](compat.cpp). It stops when a pass deletes no pair. If fewer than $L$ edges have any remaining partner, the whole case is impossible. The checker uses signed integer additions of at most ten entries bounded by $10^{15}$ each, and 78-bit masks in unsigned 128-bit storage. A matching compatible with all the resulting pairs need not satisfy the original inequalities.

Each decompressed row of [allowed.xz](allowed.xz) consists of the hull number, $L$, and 78 hexadecimal masks. Enumerate the edges $ij$, $i<j$, in lexicographic order, starting at zero. Bit $b$ of mask $a$ permits the pair $(a,b)$. The [log](pairs.txt) counts the possibilities.

## Two quadrilaterals

At $L=2$ every surviving pair specifies the entire contact graph. There are 126,583 pairs on 105 hulls. For every nonedge of $T$, compute the number of common contacts **after both deletions**, truncated to three. Apply the [one-quadrilateral nonedge intervals](../single/README.md) to this count. Their proof needs the absence of pentagons and works for any number of quadrilaterals. Use the same previously checked formula for each marked face. Exactly four distinct face prices change. The two diagonals, in contrast to the 300 nonedges of $T$, are already paid for by their incident faces.

[twocheck.py](twocheck.py) tabulates each nonedge cost for all four possible counts and uses the actual counts for each placement. The adjacency matrices are binary and each entry of the square is at most 28, so signed 8-bit storage suffices. Each of the 300 nonedge prices has absolute value below $2^{53}$ in units of $2^{-40}$ before summation. The final addition uses Python integers.

[The initial fit](twocuts.py) treats every position on a hull together, leaving [18,879 pairs on 74 hulls](two.xz). [A second fit](paired.py) minimizes over just these explicit pairs, leaving [13,174 pairs on 25 hulls](end.xz). Then [groups.py](groups.py) chooses a most frequently occurring edge, removes all pairs containing that edge as one group, and repeats to exhaustion. This partitions the residual pairs into 593 groups. The [group verifier](groupcheck.py) runs the full price check on every assigned pair. In the three pair lists, a line starts with the hull number. Each remaining integer has the form $78a+b$, with $a>b$ the two zero-based hull edge numbers.

The group tests leave [4,467 placements](groups.xz). The last reduction has two components.

* [paired_keys.py](paired_keys.py) compares marked pairs by relabelling the entire triangulation. Try either edge first, order its endpoints, and start at either incident face. Each traversal gives a full adjacency tuple and the positions of the other edge, with the first edge at vertices 0 and 1. Identical keys give an explicit isomorphism carrying the unordered pair to the other pair. Compare to all $\binom{78}{2}$ choices on the same hull. A mark equivalent to an already excluded one can therefore be dropped. A pair of edges sharing a face is intrinsically impossible here. If the traversal misses an equivalence it still supplies a valid cover.
* Of the 4,467 positions, 4,204 have no equivalent exclusion. Fit one separate inequality per representative of the resulting 2,513 classes. The [first individual replay](isolated_check.py) leaves [351 classes](duos.txt). Only the affected four marked prices need to be added to the 52 ordinary prices. The [fine replay](polished_check.py) uses a tighter interpolation tolerance and 214 nonedge subintervals. Each final score is a certified lower bound on $10^9(E-U)$, rounded down from the lower Arb endpoint. The [final table](last.txt) includes the hull number, the two positions in the lexicographic list of 78 edges, class size and score.

The numerical fits in [fit.cpp](fit.cpp) use the all-short nonedge intervals for a preliminary proposal. In the later pair fits they account for an affected nonedge losing one or two common neighbors. These choices only affect proposals. The proof always reconstructs the actual 76-edge contact graph before testing nonedges. Precomputation and regrouping never transfer a supporting-plane test to the wrong diagonal.

Exactly 317 classes remain after the [fine checks](pair-runs.txt). For the six with a four or a seven, [regular.py](regular.py) verifies both halves of a selected short edge in each class. The intervals $[.56,.815]$ and $[.815,.90]$ have the exact common grid point 1536. The kernel skips a subbox only when its interior misses the requested interval, retaining the shared endpoint in the other subbox. A partially overlapping box can always be priced on its entire domain. The [12 positive tests](regular.txt) have minimum surplus above .00075484. The other 311 representatives, or 697 placements on 11 hulls, all have degrees five and six. Their scores give $E\ge310.464902317$. In [last.txt](last.txt) they are precisely the rows with a degree-five-and-six hull. See [the combined index](../remaining.txt) for the corresponding hull numbers.

For a replay use the `current` driver. The two-diagonal phase operates on the numerical work directory from the matching calculation. It regenerates and checks the pair, grouped and individual trials, then checks the 12 final half-intervals. Each trial is accepted only through its integer and interval tests. The compressed lists contain positions, with no numerical factors assumed correct.
