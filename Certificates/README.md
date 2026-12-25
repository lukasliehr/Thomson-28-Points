# Certificates

The computational part of the proof consists of the statements that
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf) calls
certificates. Each of them is established by exact data on which the Lean kernel evaluates a
checker. The checkers and the theorems that derive a mathematical statement from an accepted check
are in [LeanCode](../LeanCode). This folder holds the data: 5,294 Lean modules in 21 compressed
archives.

The modules are modules of the Lake library `T28`. The file `<Name>.lean` in an archive
`Certificates/<folder>/<family>.tar.xz` is the module `T28.<Name>`, and Lean needs it as
`LeanCode/T28/<Name>.lean`; the program [unpack.py](unpack.py) writes these files. The folders and
archives only sort the modules, and the name of a module is unique.

| Folder | Statement | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [Reference](Reference) | The comparison near the configuration $X$ of the theorem: a positive semidefinite matrix of order 252 and a sum of squares (Section 5) | 3 | 0.4 | `T28.Ref.Cert.psdB`, `T28.Ref.compareB` |
| [Grid](Grid) | Tables of lower bounds for the angles of a spherical triangle and for the other functions of a face, at the 115,240 nodes of three grids. All energy bounds for triangulations use them (Section 8) | 11 | 2.5 | `T28.Face.tabs`, `T28.Face.cred_sound` |
| [Classes](Classes) | Energy bounds for all triangulations with given numbers of vertices of each degree. They exclude six classes and three regions of classes at once (files `GenKa…`, `GenKc…`, `GenKr…`), they give the prices for the search in eight other classes (files `GenKm…`, `GenKs…`; Section 10), and they exclude vertices with eight or more neighbours (files `Eight…`; Section 9) | 434 | 1.2 | `T28.GenKr05.shut`, `T28.GenKs13g.slk`, `T28.C8.deg_le` |
| [Search](Search) | The searches in the sixteen remaining classes, 153.1 million steps. They leave 5,031 triangulations that the test with nine labels does not exclude: the lists in the files `GenRestA` (2,715) and `GenRestB…` (2,316). The two digits after `GenC` are the class (Section 11) | 3,467 | 121 | `T28.Gen.C21.among` and the same theorem for the other classes, `T28.GenW.restK` |
| [Hulls](Hulls) | Bounds for single triangulations: the table with nine labels (file `HullCertData9`), the bounds that exclude all but six of the 5,031 (files `HullCertPA…`, `HullCertPB…`; Section 12), and the bounds for the sets of long edges in the six triangulations that remain (files `HullCertPR…`; Section 13). The files `HullCertPG…` contain functions that several of these bounds share | 822 | 17.5 | `T28.Nine.ent`, `T28.HC1.PA.all`, `T28.HC1.PB13.all`, `T28.HC1.PR226.list` |
| [Pieces](Pieces) | Bounds for the six triangulations with prescribed intervals for the edges, 555 pieces in 555 files: 373 for the triangulation of $X$ (files `OnePRef…`) and 182 for the five others (files `OnePV…`, `OnePW…`, `OnePX…`, with the number of the triangulation). The files `OneOutT` and `OneAxT` contain tables that the pieces share (Section 13) | 557 | 18.3 | `T28.Cov.X226`, `T28.Cov.X171`, `T28.Cov.X211`, `T28.Cov.X213`, `T28.Cov.X219`, `T28.Cov.X225` |

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). A
*triangulation* is a triangulation of the sphere with 28 vertices, 78 edges and 52 faces; the
convex hull of a global minimizer of the energy gives one, and the certificates of the folders
`Classes`, `Search`, `Hulls` and `Pieces` show that it is the one of $X$. The *class* of a
triangulation is given by its numbers of vertices of degree four and of degree seven. The
certificates for the critical point, for the distances and for the supporting planes (Sections
4, 6 and 7) and the covers of the six triangulations by pieces (Section 13) have their data in
the modules of [LeanCode/T28](../LeanCode/T28).

The third column gives the number of modules, the fourth the size of the archives. An archive
`<family>.tar.xz` contains the modules whose names begin with `<family>`, with these exceptions:
`GenRest` contains also the table `GenPackT`, `OnePVWX` contains the pieces `OnePV…`, `OnePW…` and
`OnePX…`, and `OneTables` contains `OneOutT` and `OneAxT`.

## Data modules

A data module contains natural numbers, most of them in hexadecimal notation (`hex% "…"`) or as text over
an alphabet of 64 characters (`packed "…"`), definitions that arrange them, and theorems that the Lean kernel
proves by evaluating a checker on the data: theorems of the form
`check data = true := by decide +kernel`. Some modules contain only data, and the theorems are in
other modules of their family. All of them were written by programs. The header of a module often
names its program; the programs are not part of this repository, and nothing in the verification
depends on them: Lean checks the modules as they are.

The unpacked modules have 345 MB, the 21 archives 161 MB. The largest archive is
`Search/GenCs22k.tar.xz` with 32 MB.

## Unpacking

Lean needs the data modules as `.lean` files in `LeanCode/T28`. From the root of the repository:

```sh
python3 Certificates/unpack.py
```

This writes the modules of all archives into `LeanCode/T28` and then compares all 5,856 modules of
the three libraries with [MANIFEST.sha256](MANIFEST.sha256), which lists the SHA-256 of every
module, a data module in its unpacked form. It takes less than a minute and needs Python 3 only.

```sh
python3 Certificates/unpack.py --check    # only compare the modules with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked modules again
```

On Linux the comparison can also be made from the root of the repository by
`sha256sum --quiet -c Certificates/MANIFEST.sha256`. The file
[LeanCode/T28/.gitignore](../LeanCode/T28/.gitignore) keeps the unpacked modules out of the
repository.
