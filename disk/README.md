# Two rings and a disk cover for the .90 problem

**Theorem.** A stationary 28-point configuration with \(E\le310.491543\) and a triangulation of its hull with all chords at most .90 has at most one degree-four vertex. Added diagonals count as edges throughout.

The [degree and face bounds](../incidence/README.md), [short separators](../separators/README.md) and [link-sector proof](../link/README.md) reduce the cases with \(f=n_4\ge2\) to the following list, where \(s=n_7\). Every other vertex has degree five or six.

| Fours | Sevens |
|---:|---|
| 2, 3 or 4 | 0, 1, 2 or 3 |
| 5 or 6 | 0, 1 or 2 |

Run `python -B disk/run.py 3` after the global geometric prerequisites. The [replay log](../logs/disk.txt) includes the four-color proof and the verification of the shared three-color table. The calculation uses no external graph generator in these profiles.

## A unique second ring, up to the root choice

Each four has an induced 4-cycle as its link. Its neighbors have degrees between 5 and 7 with at most two fives. At each four evaluate the lexicographically least cyclic word of neighbor degrees, allowing either direction. Choose a root with the **largest** of these least words. This is purely a choice of labels.

For a root of degree four no vertex beyond the first ring touches two nonconsecutive vertices of that ring. Such adjacencies create a chordless four-cycle through the root. The singleton on one side must be a four adjacent to the root, contradicting independence. Each consecutive pair has exactly one common neighbor on its outer side, and these four vertices are distinct. At a first-ring vertex of degree \(d_i\) the exterior part of its link is a path with \(d_i-4\) edges joining the two prescribed outer neighbors. The paths have no further identifications, by the nonconsecutive restriction, the two-common-neighbor property of each rim edge and simplicity of individual links. Their concatenation is the second ring. The stars of the root and its four neighbors fill the resulting disk. All possible further diagonals and vertices lie on the other side.

Consequently [cover.cpp](cover.cpp) can initialize the full two-ring patch from four digits alone. It uses no assumptions about equality of lengths or geometric symmetry. At another closed four, replace every current neighbor degree below five by five and take the least word of that list. Each of the eight words can only increase as the map is completed. If the current minimum exceeds the root word the branch cannot give the chosen labelling.

## Recursion

Maintain simple polygonal holes and the adjacency mask of each vertex. Choose an oriented boundary step of the active hole. The third vertex of the next triangle on that side is either new or another vertex of that boundary. These two alternatives insert a new boundary vertex or split the disk into smaller disks respectively. Newly inserted diagonals may not duplicate an existing edge. Two-vertex pieces need no face, and a three-sided piece must be empty by faciality of every 3-cycle, since there are already vertices outside it. The initial and recursive disks have simple boundaries. The union of the masks of **all** boundaries determines which vertices are still open.

Each completion of an actual map is preserved by these tests.

* Degrees cannot exceed seven. Once all \(s\) sevens are present, remaining degrees cannot exceed six. The number of current degrees at least six cannot exceed \(16+f-s\), and the number of closed fives cannot exceed \(12-2f+s\).
* A vertex on no boundary must have reached degree at least four. Closed fours are independent. Every undetermined four must be either new or open at current degree at most four. The analogous count of possible sevens includes every open or new vertex and all closed sevens.
* Each edge has exactly two common neighbors in the final triangulation. Reject a third as soon as it occurs, and if both are known then an unfilled incident face can only use an existing common neighbor. At a saturated endpoint, the other edge of the next face must already be the neighboring boundary step. A previous edge elsewhere in the drawing cannot enter a fresh hole.
* Stop only at an exhausted cover. In a completed map check vertex and degree counts, as well as the restrictions on the neighbors of all fours. The stack is restored across sibling calls. Each open hole would require at least two of the 52 triangular faces, so the fixed stack size is sufficient.

No isomorphism test discards a partial patch. Labels of new vertices can always be assigned in order of discovery. Each step fills a triangle.

## Pricing the completed maps

The four-color estimate was needed only at the profile level. The final maps receive the existing [165-entry table](../sieve/short900.json). The direct label for a vertex depends on degree. If that fails, try alternate starts and single-vertex improvements. A fresh exact sum is required for every rejection. The faces and their opposite vertices are reconstructed from the common-neighbor masks. The emitted rows contain **sorted adjacency lists**, so they must not be used as cyclic words for a face traversal.

There are 5,450,163,213 recursive calls and 191,777,088 terminal visits with the requested numbers of vertices, fours and sevens in the recorded run. These figures include repetitions and visits rejected in the final link checks. Only 1,861 records reach [solve.py](solve.py). Compare full adjacency strings after deterministic relabellings beginning at ordered facial triangles. Equal strings imply an isomorphism. The 443 representatives fall to 355, then 33, then five in the [integer pair verifier](../sieve/engine/replay.cpp). The [remaining five](end.txt) have exactly two fours and one seven.

Finally [terminal.py](terminal.py) checks explicit [angular witnesses](edges.npz) on these five graphs using [the .97 crossing consequence](../caps/CROSSING.md) and the [continuous angle bound](../maps/README.md). Their smallest surplus above 310.491543 exceeds .035. The angular factors were fitted separately by [search.py](search.py). A nonpositive bound in the verifier would leave a hole in the proof and causes the run to fail.
