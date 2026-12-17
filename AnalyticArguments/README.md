# Analytic arguments

[Read the paper](analytic_arguments.pdf) · [TeX source](analytic_arguments.tex) · [Verification guide](../Certificates/README.md)

The paper states the theorem, separates out the assertions established by
finite computation, and explains how those assertions imply optimality and
uniqueness. Green links lead to the detailed arguments and checkers in this
repository. The proof uses the common catalogue for all contact counts.

| Pages | Argument |
| --- | --- |
| 1–2 | The exact equilibrium, symmetry, energy enclosure and shape of the hull |
| 3–5 | Force identities, harmonic shifts, separation, exposure and the contact graph |
| 6–7 | Lower bounds on labelled triangles and the signed turn across a supporting edge |
| 8–13 | Short separators, the spherical perimeter bound, degree restrictions, parent counts and disk enumeration |
| 14–17 | Pentagon exclusion, matchings of deleted edges and localization at 77 and 78 contacts |
| 18–20 | Alignment, stationarity at both endpoints and the positive matrix comparison |
| 21–23 | Interval coverage, spline witnesses and conclusion of the proof |
| 24–25 | Reproduction, implementation assumptions and additional checks |
| 26 | Exact decimal parameters, energy endpoint and the 52 labelled faces |

The [linked proof](../Certificates/Reference/PROOF.md) is a shorter web version.
The [strategy notes](../Certificates/Reference/ROUTE.md) explain the relation to the
earlier point counts. Intermediate bounds in those notes describe the development
of the proof.

## Typesetting

The TeX source is self-contained. Run the following in this directory with
pdfLaTeX, Latin Modern and the standard LaTeX packages listed in the preamble.

~~~sh
pdflatex -halt-on-error analytic_arguments.tex
pdflatex -halt-on-error analytic_arguments.tex
~~~
