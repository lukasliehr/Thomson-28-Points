# The remaining hulls and one missing contact

Work with a triangulation $T$ of the actual convex hull of a stationary configuration of unordered energy $E\le E(X)<U=310.491543$. Let $H$ have all chords through $.90$, $L=78-|E(H)|$, and $p$ be the number of pentagonal faces of $H$. Write $f=n_4$ and $b=n_7$ in $T$. By [the degree-eight exclusion](../valence/README.md) the other degrees are five and six.

## Results

* **Global lower bound.** The minimum energy is strictly greater than $310.412921527$.
* **Hull reduction.** If $b\le3$, [hulls.xz](hulls.xz) covers $T$ up to relabelling with 4,702 records, without a maximum-edge hypothesis. For $b\ge4$ there are six remaining degree pairs in the table below. None permits a pentagon. Those six families still require full map covers.
* **One missing contact.** If $L=1$ then $f\le1$ and $b\le2$. The [remaining list](single.xz) has 25,284 marked positions on 1,550 triangulations. It excludes the [candidate graph](../mixed/one/README.md). Every other case with at least two fours has been excluded in this branch.
* **Face counts.** For a noncongruent global minimizer, [counts.txt](counts.txt) gives 239 necessary tuples $(f,b,n_8,L,p)$ with 20 degree distributions. These are upper bounds on possibilities. The rows have no verified realizations.

| $f$ | $b$ | Possible $L$ when $b\ge4$ |
|---:|---:|---:|
| 2 | 4 | 2–9 |
| 2 | 5 | 5–9 |
| 3 | 4 | 3–9 |
| 3 | 5 | 7–9 |
| 4 | 4 | 4–9 |
| 5 | 4 | 6–8 |

In particular a pentagon forces $f,b\le3$. If $f\ge4$ then $b=4$, and all the nontriangular faces of $H$ must be quadrilaterals.

## 1. The full chord interval

Start with the [wide catalogue](../pending/distinct.xz) for zero or one four, obtained by verifying two tables on all supporting triangles and enumerating the [minimum-degree-five parents and their inverse surgeries](../core/README.md#3-covering-all-the-maps). Removing the 94 rows with an eight leaves 22,665.

For $2\le f\le5$ and $0\le b\le3$ run [the two-ring recursion](../disk/README.md) once per degree pair with the two wide tables and [the new table](../valence/v8.json). Its graph construction uses the full-width small-cycle bounds. The choice of table is the only place where the numerical chord interval enters. The [sixteen runs](../logs/reprice.txt) have 6,611,650,728 recursive visits, 232,147,254 terminal visits and 31,519 records after pricing. These numbers include repeated labellings.

[refine.cpp](refine.cpp) reconstructs the 52 faces and all the opposite vertices directly from the 78 edges. Use each of the three tables with up to 512 starts. Change the order of the single-vertex improvements and sometimes perturb the current best labels. The deterministic unsigned integer shifts only choose which assignments to try. Every conclusion uses a fresh sum of all 28 vertex and 52 face entries and the base after checking every label. The [integer magnitude bounds](../sieve/README.md) are unchanged. In the marked version there is one additional summand bounded by $2^{40}$. A negative result still gives a valid energy lower bound.

This leaves 3,983 records at $f\le1$, and 2,760 with at least two fours. For the 50 records with at least three fours use 8,192 starts, leaving 39. Group the resulting higher-degree records by full adjacency after relabelling. The strongest verified score among any isomorphic copies applies to the whole class. A missed isomorphism only introduces redundancy. The [final comparison](../logs/reduced.txt) leaves 719 further representatives.

Each line of [hulls.xz](hulls.xz) is a comma-separated adjacency word followed by an integer $m$ with $10^{10}(E-U)>m$. The letters encode vertex numbers by subtracting 97 from their ASCII values, including the two symbols after z. Rows can have sorted or cyclic neighbor lists. Use adjacency for matching and finding faces. The least $m$ is $-786214730$. For the families outside this catalogue, $f\ge2,b\ge4$ and $n_8=0$. The [affine sector bound](../valence/README.md) gives $10^{10}(E-U)>-376192014$ there. Thus the stated global lower bound follows from the wide graph calculation alone. It uses no assumption that a minimizer has 78 contacts.

## 2. One quadrilateral

Begin with the [earlier complete marked list](../diagonal/remaining.xz) and its [price correction](../diagonal/README.md). For each unresolved mark use 96 more starts, applying its own correction to every trial label improvement. This leaves 29,902 marks in 2,130 rows, including 1,100 marks at $f\ge2$. The further 512-start pass is useful for the low-degree cases. The proof for $f\ge2$ already starts on the larger 1,100-mark list.

For each of those 1,100 records delete the specified edge $e$ from $T$ when counting common neighbors. The [pair checker](../sieve/engine/replay.cpp), built with `ONE_DIAGONAL`, decodes the complete adjacency word followed by two letters for $e$. It checks the edge and the two common neighbors of its endpoints. Class 4 is an edge of $H$ and class 5 is $e$, with intervals $[.562,.90]$ and $[.90,1.078]$ respectively. For pairs outside $T$ use $k$ common neighbors in $H$, truncated to three. The lower chord limits for $k=0,1,2,3$ are $1.16,.97,.903,.903$, by [the sharpened common-neighbor result](../long/README.md), [crossing](../caps/CROSSING.md) and [exposure](../caps/EXPOSURE.md). A quadrilateral diagonal has two common contacts, and no pentagon is possible here. The other end of the chord interval uses [Cauchy–Schwarz](../sieve/README.md#pair-factors-and-angles) on the common contacts.

[pair.py](pair.py) uses the same fixed-point Legendre bounds and independent replay as the triangular proof, with one extra interval. The [three passes](../logs/marked-pair.txt) leave 1,092, 453 and 194 marked graphs. [terminal.py](terminal.py) checks all 194 against [angular.npz](angular.npz), including equality of the complete ordered list of graph words and marks. Each test uses [the two modified face integrals](../mixed/one/README.md#checking-the-exceptional-faces) for the actual long edge in $[.90,1.078]$, with $\kappa=1/4$. The other 50 triangles have the ordinary .90 domains. Here the no-common-contact limit of 1.14 is already sufficient, and no Gram penalty is required. The [least certified margin above $U$](../logs/marked-angular.txt) exceeds .00716. This proves $f\le1$ when $L=1$.

For $f\le1$ retain only rows surviving the stronger label search and the full-width catalogue. The two enumerations use the very same adjacency words from the wide parent catalogue. A [second run](../logs/repeat.txt) reproduced the reductions from vertex labels and both compressed lists. [single.xz](single.xz) has the [same three masks](../diagonal/README.md#the-finite-list-for-one-deleted-contact) as before. The marks still refer to the supporting diagonal of $T$, even when deleting a different diagonal from another triangulation gives the same contact graph.

| $f$ | $b=0$ positions | $b=1$ positions | $b=2$ positions |
|---:|---:|---:|---:|
| 0 | 5,474 | 8,990 | 1,187 |
| 1 | 3,487 | 5,232 | 914 |

## 3. Integer incidence counts

[roles.py](roles.py) starts from the [link and star profiles](../profiles87/LINK.md). Remove $L=0$ by the [78-contact theorem](../frontier/README.md), remove all eights, and impose the two list memberships on the degree counts where applicable. These operations leave 245 rows.

Use the nine [incidence inequalities](../incidence/README.md#coupling-counts-around-vertices) again. The earlier supporting planes relax the distribution of polygon roles. Here there is an exact small integer calculation on those roles. Write $q=L-2p$. At one vertex use $k$ long spokes, $e$ consecutive pairs, $a$ occurrences of role 1 and $s$ occurrences of role 4. A pentagon has one fan root, two endpoints of the fan diagonals other than the root, and two ears. Its five vertices are distinct. Introduce $y$ for a pentagon ear at this vertex. Allow $0\le y\le\min(a,1-e-s)$. The local vector is
$$
     (k-2e-s,\ a-y,\ e,\ s,\ y).
$$
The first two entries count quadrilaterals at which the vertex is a diagonal endpoint or an opposite vertex. Their sum cannot exceed $q$. The final three count the three pentagon roles, with sum at most $p$. Their combined global totals are
$$
    (2q,2q,p,2p,2p).
$$
For each of the nine certificates, process the 28 degrees in a fixed order. The table for the empty prefix has zero cost at zero and infinity elsewhere. For each permitted local vector, translate the preceding table by that vector and add the verified corner price $A(K)$ at this vertex. Take the elementwise minimum, truncating above the target. Induction gives a lower bound for every compatible assignment at the terminal vector. Substitute that value directly in the sum of face inequalities, without the four free rates. Values are scaled by $10^{13}$ for $2E$. The absolute local prices are verified below $2^{53}$. Even a path from the infinity sentinel $2^{60}$ cannot reach a finite entry or overflow signed 64 bits in 28 steps.

Taking the strongest of these inequalities and the applicable hull scores removes six more tuples. The [count log](../logs/roles.txt) reports the remaining 239. The inequalities only give necessary conditions. In particular different vertices' role choices need not belong to one common map.

## Replay

From the reference directory, `python -B verify.py current --jobs 3` runs the reduction and its prerequisites. To replay just these final steps after the preceding checks, run

~~~sh
python -B residual/reprice.py 3
python -B residual/roles.py
~~~

The [optional proposal code](fit.py) reads the output of the last marked pair pass, a temporary work directory and a worker count. It needs SciPy. It is not used in the verification. The checker reads only the stored integer arrays and its own reconstructed graph data.
