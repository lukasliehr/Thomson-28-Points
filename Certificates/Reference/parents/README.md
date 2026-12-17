# Counting the parent maps independently

The [inverse operations](../core/README.md#3-covering-all-the-maps) require every simple triangulation of the sphere of minimum degree five on 27 and 28 vertices. The input lists come from [plantri](../sieve/vendor/plantri.c). A short [second program](count.cpp) verifies their completeness by counting triangulated disks. The proof uses no assertion about the generator's internal recursion.

| Vertices | Distinct unrooted maps in the file | Rooted maps from that file | Rooted maps by recurrence |
|---:|---:|---:|---:|
| 27 | 329,824 | 97,968,165 | 97,968,165 |
| 28 | 1,204,737 | 373,267,186 | 373,267,186 |

A map records the embedding, with a simultaneous reversal of all rotations allowed. Rooting means distinguishing an ordered triple forming a face. Removing its interior gives a triangulated disk with three numbered boundary vertices. Conversely every such disk gives a rooted sphere. These operations are inverse on isomorphism classes. An automorphism fixing the ordered face fixes adjacent triangles and hence the whole map.

## Disk recurrence

For a polygon with $k$ distinct numbered vertices in cyclic order let $D(d,n)$ count its simple triangulations with $n$ unlabelled interior vertices. Interior vertices have degree at least five. At boundary vertex $i$ the required degree is at least $2+d_i$, with $d_i$ between zero and three. Boundary vertices are fixed individually by an isomorphism. The use of rotations and reflections of the demand vector to cache answers is justified by renaming the boundary. It does not identify two fillings within a count.

For $k=2$ use a single edge with $n=0$, so both endpoints have excess degree $-1$ over two. In this case only, demands of $-1$ are meaningful. For $k\ge3$ replace negative demands by zero. Euler's formula gives $3n+2k-3$ edges. Thus $\sum d_i\le n+2k-6$ is necessary. A state of sphere order $N$ has $d=(3,3,3)$ and $n=N-3$.

Choose one boundary edge $xy$ with $x$ first and $y$ last. Its one triangle has third vertex $v$. Removing this triangle and the edge $xy$ reduces the demands at $x,y$ by one. There are two cases.

### An interior third vertex

Make $v$ a new boundary vertex between $y$ and $x$, of demand three. Count with $n-1$ interior vertices. The only possible obstruction to the inverse operation is that $xy$ already occurs as a chord. Such a chord splits off a triangle with boundary $x,y,v$ and some $u$ interior vertices. We must have $u\ge1$ since $v$ has degree at least five. Every boundary vertex of a triangular disk with a nonempty interior is adjacent to an interior vertex, by looking at a boundary edge. Thus $x,y$ have degrees at least three on the triangular side and at least two on the remaining side. Their glued degrees are at least four, since the chord is counted twice. This suffices for both reduced demands. Consequently subtract exactly
$$
 \sum_{u=1}^{n-1}D((0,0,3),u)\,
 D((0,d_1,\ldots,d_{k-2},0),n-1-u).
$$
The endpoints $x,y$ have no further restrictions in this product. There is only one possible copy of the chord.

### A boundary third vertex

Try each vertex strictly between $x$ and $y$ along the remaining boundary. Split into the two disks running from $x$ to $v$ and from $v$ to $y$. They have no common edge and meet only at $v$. Sum over partitions of the $n$ interior vertices. No binomial coefficient is needed because interiors are unlabelled. If $a,b$ are the excess degrees of $v$ in these disks, the demand there is
$$
 a+b\ge t=d_v-2.
$$
All other demands are already determined. Interchange the two disks and reverse both boundary words if needed to keep the smaller polygon on the left. If this polygon is just an edge, $a=-1$, it has no interior, and the right demand is $t+1$.

Otherwise $a,b\ge0$ and $t\le1$. Write $L_j$ and $R_j$ for counts with demand $j$ at $v$ on the respective sides, at fixed interior counts. For $t\le0$ the product is $L_0R_0$. For $t=1$ it is
$$
 (L_0-L_1)R_1+L_1R_0.
$$
The loop over $m$ in the program takes these differences of tails. The ordered boundary determines each gluing uniquely. Every call decreases the interior count or, at equal interior count, the boundary size.

### Integer checks

The cache encodes the demands as base-four digits preceded by a leading one and appends the interior count in five bits. There are at most 28 digits, so the key has at most 62 bits. Hash collisions in the dictionary are resolved by key equality. Counts use unsigned 64-bit integers. Each addition and multiplication has an overflow check, and each subtraction has an order check. The program refuses compilation with assertions disabled.

## Counting the generated files

Read each list of cyclic orders, requiring distinct neighbours, no loops, minimum degree five and $6N-12$ entries. If $y,z$ follow one another around $x$, the program requires $x,y$ to follow one another around $z$ and $z,x$ around $y$. These conditions also imply symmetry of adjacency. Thus the cycles define a triangulation of a closed orientable surface, with one cyclic link at every vertex. The traversal below requires connectivity. The Euler characteristic is $N-(3N-6)+(2N-4)=2$, giving the sphere.

Each vertex $x$, starting neighbour $y$ and direction in its cyclic list specify one ordered facial triple $(x,y,z)$. There are $12(N-2)$ choices. Starting with $x$, discover vertices in queue order, following the chosen direction throughout. At a newly reached vertex begin its list at the parent that discovered it. Record every degree and every neighbour's discovery number. This complete code determines the rooted map including its first ordered triple. Conversely an isomorphism taking one ordered triple to another preserves discovery order and the full code.

Select the greatest ordered triple of degrees lexicographically, then the least code on triples attaining it. These choices are invariant under unrooted isomorphism. The number $s$ of occurrences of this least code is the size of the full automorphism group by freeness at an ordered face. Thus this map contributes $12(N-2)/s$ distinct rooted maps. Sort the complete unrooted codes and require that none repeat. Now the two computed sums count subsets of the classes counted by the recurrence. Equality proves exhaustiveness, including triangulations with separating triangles.

## Reproduction

Run the following command at the reference directory for [the parent check alone](replay.txt).

~~~sh
python -B sieve/run.py --parents
~~~

Both global verification routes run the check on the generated files before using those very files in the hull sweep. The checker stores at most one 184-byte code per input map while checking each order. The census needs no stored lists in the proof package.
