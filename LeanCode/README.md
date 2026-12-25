# LeanCode

The Lean code of the verification: the checkers with their soundness theorems, the search over the
triangulations, and the analytic part of the proof. The folder is the source directory of three
Lake libraries; the module `T28.Final` is the file `T28/Final.lean`.

| Path | Contents |
| --- | --- |
| [T28](T28) | The proof of the theorem for 28 points. The folder holds 549 modules with 76,019 lines: definitions, soundness theorems, the analytic arguments, and the certificates with little data. All modules lie in this one folder, and the name of a module begins with the name of its topic; the table below lists the topics. The 5,294 data modules of the certificates are modules of the same library. They are stored in [Certificates](../Certificates), and [Certificates/unpack.py](../Certificates/unpack.py) writes them into this folder. |
| [CAP](CAP) | Checkers and soundness theorems that are not specific to twenty-eight points, from the library Lean4CAP: packed arithmetic (`Core`), interval arithmetic (`Interval`) and positive semidefinite matrices (`PSD`). 12 files with 2,622 lines. |
| [CAPNumeral](CAPNumeral) | The notation `hex% "…"` for large natural numbers. It is an elaborator; it only produces `Nat` literals, and the kernel checks every statement about them. |

The proof ends in [Showcase_WithProofs.lean](../Showcase_WithProofs.lean), which derives the
theorem `Thomson28.thomson_28_points` from two theorems of the library: `T28.thomson28` of
[T28/End.lean](T28/End.lean), which contains the critical point, the unique minimizer, its energy
and its symmetry group, and `T28.Shape.polyhedron` of
[T28/ShapePolyhedron.lean](T28/ShapePolyhedron.lean) on the convex hull.

A checker is a function with values in `Bool` that computes with natural numbers and integers. A
certificate is accepted by a theorem `check data = true := by decide +kernel`, which the Lean
kernel proves by evaluating the checker; the soundness theorem of the checker turns this into a
mathematical statement. The elaborators `hex%` and `packed` (in `GenText`, `GenTextU`, `GenTextUW` and
`GenWText`) only write number literals and definitions, which the kernel checks like every other
term. No file uses `native_decide`, `sorry` or an additional axiom.

## The modules of T28

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The
second column gives the number of the modules that are stored in this folder.

| Modules | Number | Topic |
| --- | ---: | --- |
| `Model`, `Minimizer`, `Stationary` | 3 | Sections 3 and 4. Configurations, the energy and the family $X(a,b,c,d)$ (`T28.conf`); existence of a minimizer (`T28.exists_minimizer`) and the equations of equilibrium (`T28.stationary_of_minimizes`). |
| `Ref…` | 53 | Sections 4, 5 and 15. The critical point with 100 decimal places (`T28.S06_proof`), the inner products of $X$ (`T28.Ref.pairs`), its symmetry group (`T28.Critical.symmetries`), and the comparison near the configuration (`T28.Ref.compareB`) with its certificate (`RefCert…`, `RefDatB…`). |
| `Harmonic`, `Zonal…` | 5 | Section 6. Legendre polynomials, the addition theorem for spherical harmonics, and the lower bounds for sums over all pairs of points (`T28.series_pairs`). |
| `Two…` | 92 | Sections 6 and 7. Bounds with marked points: the least distance (`T28.Two.s07`), common contacts (`T28.Two.s09`), contacts are edges of the hull (`T28.Two.s11`), and the distance of the supporting planes from the centre (`T28.Two.s19`), with the checkers for these inequalities. |
| `Hull…` (without `HullCert…`), `Geometry…`, `Global…`, `Physical…`, `Mask` | 53 | Section 7. The convex hull as a triangulation of the sphere: faces, cyclic order of the neighbours, angle sums and Euler's formula. |
| `Fan…` | 5 | Section 7. Every cycle of three edges is a face (`T28.Two.s15`, with `FanCycle`), and the lemmas on an edge and its opposite pair (`FanEdge`, `FanCharged`). |
| `Face…` | 60 | Section 8. The energy bound for a fixed triangulation (`T28.Face.hull_bound`), and the lower bounds for the function of one face on a grid (`T28.Face.listS`, `T28.Face.listM`). |
| `Class…`, `Eight…` | 42 | Sections 9 and 10. The energy bound for all triangulations with given numbers of vertices of each degree (`T28.Cls.class_bound`), and the bound seven for the degrees (`T28.C8.deg_le`). |
| `Gen…` | 114 | Sections 10, 11 and 14. The certificates for the single classes (`GenK…`), the search with its soundness theorems (`T28.Gen.runs_sound`, and `T28.GenW.runs_sound` for the six classes whose search starts at a vertex of degree seven and adds the prices with weights), the results of the search for each class (`GenC…`), and the conclusion that one triangulation is left (`T28.Gen.hull`). |
| `HullCert…`, `SplitOrd` | 56 | Sections 12 and 13. The bounds for a single triangulation: the test with nine labels (`T28.HC9.nine_none`), prices for the edges (`T28.HC1.hull_sound`), and trees over the sets of long edges (`T28.HC1.tree_sound`). |
| `One…` | 26 | Section 13. The pieces, which are bounds for one triangulation with prescribed intervals for its edges (`T28.One.piece_sound`). |
| `Cov…` | 30 | Section 13. The covers of the six remaining triangulations by pieces (`T28.Cov.out171` and the same theorem for 211, 213, 219 and 225; `T28.Cov.snear_all` for the triangulation of $X$). |
| `ShapeDefs`, `ShapePolyhedron` | 2 | Section 16. The definitions of the statement that concern the polyhedron, and the faces of the convex hull (`T28.Shape.polyhedron`). |
| `Interface`, `Basics`, `Rows`, `Main`, `Final`, `All`, `End`, `Lib` | 8 | Sections 2 and 14. The statements that connect the parts, and the assembly of the proof (`T28.main_of_hulls`, `T28.thomson28`). `Lib` lists the modules of Mathlib that the library imports. |

## The labels of the points

The statement of [Showcase.lean](../Showcase.lean) and the library use the same labels 0 to 27: the
points 0 to 3 are the vertices of the regular tetrahedron, and 4 to 15 and 16 to 27 are the two
orbits of twelve points. The triangulation of $X(a,b,c,d)$ in the library (`T28.Ref.refRow`) uses them,
too. The stored lists of triangulations number the vertices in their own way, and the theorems relabel
the points.

## Names in the comments

The comments of the files use the following names.

| Name | Meaning |
| --- | --- |
| `S06`, `S07`, …, `S24c` | The statements that connect the parts of the proof, defined in [T28/Interface.lean](T28/Interface.lean). The text uses the same names. |
| `A02` to `A41`, `C01` to `C10`, `D03` to `D06`, `T01` | The numbers of the analytic lemmas, the certificates, the definitions and the tables in an earlier version of the text, called the blueprint in the comments. In the names of the search, `C00`, `C10`, … are classes instead: see below. |
| the reference configuration | The configuration $X(a,b,c,d)$ of the theorem at the critical point. |
| contact, long, short | Two points are in contact if their distance is at most $0.9$. An edge of the convex hull is short if its end points are in contact, and long otherwise. |
| hull, row | A hull is a triangulation of the sphere with 28 vertices, the convex hull of a minimizer whose faces are cut into triangles. A row is one of the six triangulations with the numbers 171, 211, 213, 219, 225 and 226; the triangulation 226 is the hull of $X(a,b,c,d)$. The numbers are the positions in the list `T28.Gen.A.HL`. |
| class | The set of the triangulations with $n_4$ vertices of degree four and $n_7$ vertices of degree seven. The digits in the name of a module are these two numbers: `GenKs13g` and `GenCs13g` treat the class with $n_4=1$ and $n_7=3$. The letters around the digits only name the price table. |
| word, star, letter | The letter of a vertex is its degree minus four, and the word of a vertex is the cyclic sequence of the letters of its neighbours. A star is a vertex with its neighbours. |
| token, unit | A token is one step of a stored search, and a unit is a part of a search that is checked in one theorem. |
| piece, box | A box prescribes an interval for the inner product of each edge of a triangulation. A piece is an energy bound on a box. |
| open, `T28.Open`, `T28.Gen.Rest` | Some comments call the hypotheses of an intermediate theorem open. All of them are proved: [T28/End.lean](T28/End.lean) inserts the proofs and has no hypothesis. |
| `Hull27` | The name of a namespace with general lemmas on the triangulation of the hull. Its statements are for 28 points. |
| `work/…` and other programs and files | The programs that computed the certificates and wrote the data modules, and their inputs. They are not part of this repository, and nothing in the verification depends on them. |
