# The extension through .857

**Theorem.** Suppose a stationary configuration \(Y\) of 28 distinct unit vectors satisfies \(E(Y)\le E(X)\) and some triangulation of its convex hull has all chord lengths, including added diagonals, at most **.857**. Then \(Y\) and the [tetrahedral candidate](../local/README.md) agree up to an orthogonal transformation and relabelling.

This uses the [compact theorem](../core/README.md), [global geometry](../caps/README.md), [incidence](../incidence/README.md), [general separators](../separators/README.md), [wider graph tables](../sieve/README.md), [437-map theorem](../maps/README.md), and the additional tests below. It does not impose a graph hypothesis. The extension takes more computation than the .85 version.

## At most one four

The [wide enumeration](../logs/survey-final.txt), [angular exclusions](../logs/angular.txt) and [regular maps](../logs/maps.txt) imply that through .87 and with \(n_4\le1\) only the degree-five-and-six graph 221 is possible. Its numbering is [fixed explicitly](../maps/replay.py). Here \(G\) is the squared Gram error in that numbering.

For a noncongruent stationary competitor, the local comparison gives \(G>1.33\). The angular bounds below work on pair boxes with separation .56, exposure through .903, and the .97 gap for nonedges with only one common neighbor. This last assertion comes from the [crossing proof](../caps/CROSSING.md) since the whole triangulation has edges through .90. A nonedge through .97 must cross a triangulation edge unless an intermediate vertex lies on its shorter arc, impossible by separation. The four perimeter sides at the crossing are contacts and give two common neighbors. The 1.14 no-common bound still applies.

Check the seven reference edge orbits with [modes.py](../local/modes.py). Their successive sizes are 12, 6, 12, 12, 12, 12 and 12. The reference group consists of permutations preserving the reference Gram matrix. A permutation in it preserves the total penalty and the graph for every \(Y\). It can move any violating edge of a specified orbit to a fixed representative. At no point must the other lengths in that orbit be equal.

1. [peel.py](../sieve/peel.py) proves the 54 chords in the first five orbits are **below .815**. It first bounds the sixth orbit by .825. Each test minimizes \(E-\mu G_\tau\) with one edge in the upper part of its interval. The constants for each test are in [the log](../logs/peel.txt). The proof requires the lower bound minus \(U\), plus \(\mu(1.33-10^{-7})\), to be positive.
2. [shell.py](../sieve/shell.py) imposes all first 54 upper limits in the same bound and prices a sixth-orbit edge at least .815. With \(\mu=.012\), it obtains \(G<1.277\) there, impossible. Thus **all 66** edges outside the last orbit are shorter than .815.
3. By the compact theorem some remaining edge must exceed .85. Use symmetry to choose the representative \((0,9)\) and keep the 66 upper windows. For \(M\le .857\) the [last inequality](../logs/shell.txt) with \(\mu=.015\) yields \(G<1.305<1.33\), excluding the competitor. The checker requires the sufficient 1.33. More generally the same checks give \(G<1.407\) through .86 and \(G<1.801\) through .87.

The spherical triangle calculation is the one in [the angular proof](../maps/README.md). A lower window between chord \(a/1000\) and the upper limit \(u/1000\) starts at grid index \(\lfloor2048(a-560)/(u-560)\rfloor\), and an upper window ends at the ceiling. Each is a closed superset of the needed domain. Children omitted at a window endpoint share the point with a retained child.

## Two or more fours

The [incidence theorem](../incidence/README.md) rules out any eight when \(M\le.90\). The [separators](../separators/README.md) make the fours independent. The [mark calculation](../wedge/README.md) applies with the following changes. The JSON starts with the knot in hundredths and all subsequent coefficients have scale \(10^{12}\). There are three sets of 21 Legendre coefficients, three nonedge prices, four corner offsets \(u\) and slopes \(b\), and the common slope \(q\), transfer coefficient and loss. Label 3 goes on each marked four, labels 0 and 1 retain their meaning on the ordinary vertices.

* With three selected fours [p3.json](p3.json) excludes the whole case by a lower bound above 310.49246. The unused label 2 is skipped.
* With two selected fours and at least three sevens, assign label 2 to exactly three sevens. Replace their ordinary lower bound by their exact charge. This adds \(3(7u_2+2\pi b_2-P-7q)\) to the previous expression. [p2.json](p2.json) gives a lower bound above 310.49496.

The price proof uses 42 and 120 millionths of tolerance per face respectively. [check.py](check.py) certifies the triangle domains with the marked-triangle transfer, including the loss for two marks opposite across a common edge. Both costs are strictly above \(U=310.491543\).

It remains to consider \(n_4=2\) and \(s=n_7\in\{0,1,2\}\). The degrees are counted by \((2,8+s,18-2s,s)\). [two.cpp](two.cpp) extends the [core disk argument](../core/README.md#3-covering-all-the-maps) to allow a second seven. With a seven available choose one as the root, otherwise choose a four. Keep at most \(18-s\) vertices of current degree at least six, counting the root when appropriate. Keep at most \(s\) determined sevens. As soon as this many exist, every other unfinished vertex can have final degree at most six. Until then permit degree seven. All sevens are permanent since degrees cannot decrease. Saturated endpoints force the existing third vertex in the active hole in exactly the same way as for the smaller search.

The .90 table applies on this entire domain. Counts in the [extension log](../logs/extension.txt) include repeated root and orientation choices.

| Sevens | Nodes | Completed rooted maps | After table |
|---:|---:|---:|---:|
| 0 | 2,179,718 | 64,666 | 883 |
| 1 | 56,463,415 | 1,657,810 | 2,037 |
| 2 | 1,290,673,146 | 35,708,869 | 648 |

The [integer pair check](../sieve/engine/replay.cpp) excludes all 3,568 remaining records at degree eight. This finishes the stated theorem. A [supplementary run](../logs/band870.txt) of exactly these profiles through .87 excludes 3,314 and then the remaining 254 at degree 11. The supplementary assertion **requires** the specified profiles. The two marked-vertex bounds in this section were proved only through .857.

## Replay

The independent wider stages have to be combined. Run `python -B verify.py all --jobs 4` from the research package. The optional generator for the two new charges is `python -B extend/pack.py fit` from a scratch copy with a `tmp` directory. Only the integer inputs and interval checks enter the proof. To test the extra .87 statement on the three two-four profiles, invoke `python -B extend/run.py 3 --also-870`. The checkers and proofs for .857 do not require that extra run.
