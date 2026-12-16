# Optional consistency checks

Run the following command at the project root with Python and NumPy, keeping assertions enabled.

~~~sh
python -B audit/check.py
~~~

The [Worldstream replay](replay.txt) used the committed graph lists, interval keys and score ledgers. This audit checks their agreement. The [full verifier](../verify.py) separately establishes the geometric restrictions, enumerates graphs and checks the energy inequalities. Completeness of the bundled plantri generator remains a trust assumption.

## Graphs and relabellings

[graphs.py](graphs.py) checks all 22,759 cyclic records of the wide catalogue. Every directed edge has one incident face in its orientation, all three cyclic descriptions agree, and the two orientations give the two common neighbours of the undirected edge. It checks the 4,702 hull words as adjacency sets and verifies the graph and bit-mask inclusions used between the two single-mark lists.

On the hulls requiring comparison, the audit computes all automorphisms by fixing one directed triangular face and trying every ordered image. An image of one face determines the face across each edge because its two endpoints have exactly two common neighbours. The search propagates each choice across all 52 faces. It requires a bijection on vertices preserving every adjacency, then checks closure of the resulting permutations on the 78 edges.

The resulting action checks the 17 single marks, the 1,030 pentagon placements and the paired marks. The audit compares the groups returned by [the original pair classifier](../matching/paired_keys.py) with these independently computed orbits. Each checked group must lie inside one orbit. Each discarded placement must have an equivalent placement outside the surviving list. The 4,204 retained pairs form 2,509 orbits within their respective hulls. The original classification checks 2,513 groups because it can separate equivalent placements. This gives redundant tests.

## Discrete cases and continuous partitions

[check.py](check.py) checks the nested degree profiles, the pair masks and the branch covers for higher deletion counts. For an omitted branch, it searches directly for a clique of the necessary size among eligible edges compatible with all compulsory deletions. The 231 omitted ordered cases outside the last orbit all fail this feasibility test. On the final twelve-edge orbit, expanding the ledger representatives by the independently computed automorphisms covers every one of the 3,938 subsets of sizes three through nine exactly once.

The fixed-count and two-mark ledgers must give exactly the 59 marked sets in the [leaf archive](../finish/leaves.npz). The audit decodes every cut and computes each resulting volume as a rational fraction of its full initial box. It checks pairwise disjoint interiors within each marked set and total volume one. Since the union is finite and closed, any missing point would leave a relatively open set of positive volume. This checks coverage independently of the binary tree argument.

Finally, the three sets of remaining marks must agree in the leaf and transport records. Under the automorphisms preserving each set, every open assignment must have an image already excluded or an image checked with positive score in [the final ledger](../closure/scores.txt).

## Optional arithmetic diagnostic

To replay the final 165 assignments with the C++ undefined-behavior sanitizer enabled, use a GCC installation supporting UBSan.

~~~sh
CXX="$PWD/audit/ubsan.sh" python -B closure/check.py 3
~~~

The [compiler wrapper](ubsan.sh) adds the sanitizer flags to both native kernels used by this step. It defaults to `g++` and accepts a compiler path through `UBSAN_CXX`. The same flags on Worldstream reproduced the complete final ledger without a sanitizer diagnostic. The mathematical range and rounding arguments remain those of the [final calculation](../closure/README.md).
