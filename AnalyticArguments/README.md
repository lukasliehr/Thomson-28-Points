# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, the statements that Lean takes from the certificates, and the arguments that lead from these statements to the theorem, with the names of their Lean theorems. |

The proof has two parts, which meet in a neighbourhood of the configuration $X$ of the theorem. A
local comparison says that a configuration in equilibrium that lies in the neighbourhood has a
larger energy than $X$ or is congruent to it. A global comparison says that every global minimizer
lies in the neighbourhood after a relabelling of its points. Both rest on certificates and on
analytic arguments.

* Section 1 states the theorem, which is the statement of [Showcase.lean](../Showcase.lean).
  Section 2 describes the steps of the proof, deduces the theorem from them, and explains what a
  certificate is.
* Section 3 shows that a minimizer exists and is in equilibrium. Section 4 treats the configuration
  of the theorem: the energy, as a function of the four parameters, has one critical point in a
  small box, and the parameters and the energy have the stated 100 decimal places.
* Section 5 proves the local comparison. The two configurations are aligned by an orthogonal map,
  the difference of the energies is written as a sum over the pairs of points, and one positive
  semidefinite matrix shows that the sum is positive.
* Section 6 contains lower bounds for the energy from Legendre polynomials, with marked points and
  with the equations of equilibrium as additional identities. They show that all distances of a
  minimizer exceed $0.562$ and that two points at a medium distance have a common neighbour.
* Section 7 describes the convex hull of a minimizer as a triangulation with 28 vertices, 78 edges
  and 52 faces. Every pair at a distance of at most $0.9$ is an edge, every supporting plane has a
  distance of more than $0.838$ from the centre, every cycle of three edges is a face, every vertex
  has at least four neighbours, and an edge and its opposite pair satisfy simple inequalities.
* Section 8 bounds the energy from below by a sum over the faces of the triangulation. The function
  of a face depends on its three sides only and is bounded on a grid.
* Sections 9 and 10 apply this bound to all triangulations with given numbers of vertices of each
  degree. No vertex has degree eight or more, and sixteen classes of triangulations remain. In eight
  of them the bound assigns a price to every vertex and limits the sum of the prices.
* Section 11 searches the triangulations of the sixteen classes. The search builds a triangulation
  face by face; its soundness rests on a topological lemma. It leaves 5,031 triangulations.
* Section 12 excludes all but six of them by bounds for single triangulations.
* Section 13 treats the six triangulations that remain, by dividing the ranges of their edges. Five
  are impossible, and a minimizer with the sixth one lies in the neighbourhood of $X$. This proves
  the global comparison, and Section 14 completes the proof that $X$ is the only minimizer.
* Section 15 determines the symmetry group of $X$, and Section 16 the faces of its convex hull. The
  statement on the faces needs no stored certificate.
* Section 17 describes the Lean files, lists the statements and the certificates with their theorems
  (Tables 12 and 13), and compares the proof with an earlier one that does not use Lean.

The note states the finite parts of the proof as certificates: for each it says what is asserted, and
Table 13 names the Lean theorems and the size of the data. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
