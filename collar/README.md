# The regular triangulation through 0.90

Use the [exact equilibrium](../local/README.md) \(X\) and its labels 0 through 27. Edges are the 78 pairs of reference chord length less than one. This is row 221 of the [map catalogue](../maps/h6.txt) after its permutation in [replay.py](../maps/replay.py). For a configuration \(Y\) put
\[
 D=\min_{O\in O(3)}\|YO-X\|_F,\quad
 G=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\quad
 E(Y)=\sum_{i<j}|y_i-y_j|^{-1}.
\]

**Verified comparison.** Let \(Y\) be stationary on the product of unit spheres. Require every edge to have length in \([0.562,0.900]\). On each nonedge the lower bound is \(1.14,0.97,0.903\), respectively, according as its endpoints have zero, one or at least two common neighbors in this reference graph. Then
\[
 D\le0.5193\quad\text{or}\quad G\le2.480
 \quad\Longrightarrow\quad
 E(Y)>E(X)\ \ \text{unless }D=0.
\]
No symmetry of \(Y\) is assumed. The proof uses a single matrix for this entire set. The test only needs one admissible labelling.

For a triangulated stationary competitor of energy at most \(E(X)\) in row 221 with all edges through 0.90, [separation, exposure and common neighbors](../caps/README.md) give the 0.562, 0.903 and 1.14 bounds. The [crossing argument](../caps/CROSSING.md) gives 0.97 when there is just one common neighbor. Indeed the short arc between the endpoints must cross a triangulation edge. A vertex lying strictly inside that arc is impossible by separation. The four sides at the crossing are contacts and supply two common neighbors. Thus for this branch it suffices to prove \(G\le2.480\). In particular the [map bound](../maps/README.md) \(G<2.285\) through 0.87 is already enough without further splitting. The comparison alone does not put all global minimizers in this region.

## Replay

```sh
OPENBLAS_NUM_THREADS=1 python -B collar/verify.py
```

Run at the repository root with the dependencies of [the local proof](../local/README.md). The [replay](replay.txt) took 23.4 seconds with two threads on Worldstream. The [witness](trial.npz) is about 1.7 MiB. The checker uses the local interval equilibrium enclosure, the existing algebraic checks for the zero polynomial and a copy of the exact [integer residual routine](positive.cpp) with more columns. No optimizer is used in verification.

## Proof

Align \(Y\) optimally and put \(d=Y-X\). Keep the notation \(v=x_i-x_j\), \(e=d_i-d_j\), \(r=|v|\), \(q=v\cdot e\), \(U=|e|^2\), \(V=q^2/r^2\), \(W_i=|d_i|^2\) of the [two-endpoint expansion](../local/README.md#using-the-equilibrium-equations-at-both-endpoints). It gives
\[
 \frac{E(Y)-E(X)}{1-2\eta}\ge
 \frac12 d^T H_{24}d+T_3+T_4 .
\]
This test uses \(\eta=0.194\). The coefficients of \(T_3,T_4\) are recomputed by the displayed formulas of that expansion and the five rational polynomial coefficients for each pair in the witness. Each scalar inequality is verified by [bound.py](bound.py). The proof of positivity by rational Bernstein coefficients is unchanged when \(t=|e|/r\) may exceed one. The denominator \(s=|v+e|/r\) stays positive by the new pair intervals. For \(s-1<0\), its absolute departure from 1 is bounded by the smaller of the verified upper bound on \(t\) and 1 minus the verified lower bound on \(s\). The checker requires this smaller number to be less than 1. It checks every input interval against the exact reference with Arb.

Write \(d=F w\). The verifier proves \(F^TF\succ\rho I\), \(\rho=0.999999\), and \(F^TH_{24}F\succ\operatorname{diag}(\ell)\) with every \(\ell_i>0\). To enlarge the set where the matrix comparison works, the test makes three changes.

1. Choose independent rational coefficients \(0<\theta_j<1/2\), using \(0.12\) on the three lowest trial modes and \(0.33\) elsewhere. Subtract
   \[
    \left(\sum_j\theta_j\ell_j w_j^2\right)(1-\rho\|w\|^2/R^2)
   \]
   with \(R=0.5193\). This is nonnegative when \(D\le R\). The mixed monomial \(w_jw_k\) gets diagonal coefficient \(\rho(\theta_j\ell_j+\theta_k\ell_k)/R^2\) for \(j<k\). The square \(w_j^2\) gets \(\rho\theta_j\ell_j/R^2\).
2. On each selected pair choose sign \(\sigma=1\) for the upper interval endpoint \(b\), or \(-1\) for the lower endpoint \(b\). Add the nonpositive polynomial
   \[
    \sigma\left((r^2-b^2)/2+q+U/2\right) w^T C w,\qquad C=P^TP .
   \]
   The first factor before the sign is exactly \((|y_i-y_j|^2-b^2)/2\). The archive gives \(P\) in units of \(2^{-24}\). There are 60 such terms.
3. At each vertex add \((x_i\cdot d_i+W_i/2)w^TC_iw=0\). Each \(C_i\) is arbitrary and symmetric, formed by symmetrizing the corresponding signed matrix in units of \(2^{-24}\).

All terms have degree two, three or four. Thus the same 3654 monomials suffice. [verify.py](verify.py) places \(w^TCw\) for each extra term in one additional column of the first factor and the corresponding linear coefficient in the second. For a chord the quartic part is represented twice, with \(\sigma U/4\) in the new column of the second factor and \(\sigma w^TCw/4\) added to the existing column paired with \(U\). At a vertex use the analogous split with \(W_i\) and positive sign. This maintains exact symmetry in the quadratic-by-quadratic block. The number of factor columns grows from 784 to 872.

The extra degree-two matrix \(Q=\sum\sigma(r^2-b^2)C/2\) is inserted into the linear-by-linear block separately. For each upper triangle entry of \(2^{26}Q\) the checker bounds the error of an integer proposal by 1. Reflect those entries and subtract 84 times the identity, obtaining a strict matrix lower bound by diagonal dominance. Add this to the scaled integer correction **after** checking the latter represents the zero polynomial. The original signed 128-bit residual proof applies unchanged. With 872 columns, row sums of absolute values are at most \(872\cdot2^{52}<2^{63}\), and every long dot product still has at most 3654 terms. The \(0.52\) argument to `corrections` is a numerical scaling for generating the zero polynomial. Its coefficients are checked independently. The mathematical radius \(R\) enters the verified diagonal and all scalar bounds.

Strict positivity gives the energy conclusion for \(0<D\le R\). Finally \(G\ge D^4/12\) and \(G\ge (28/3-D^2/2)D^2\) by [alignment](../local/README.md#alignment-and-gram-estimates). For \(G\le2.480\) the first inequality puts \(D^2<6\), on the increasing part of the second inequality. At \(D=0.5193\) the second lower bound exceeds 2.48058.

## Optional discovery

[discover.py](discover.py) fits the two scalar inequalities by sampled linear programs, then checks them on the continuous domains. In the matrix search it alternates corrections preserving the polynomial with projection towards the positive cone. Every third iteration uses the residual in the orthogonal complement of the polynomial-preserving corrections to update the chord and sphere matrices. Negative eigenvalues in a chord multiplier are clipped to zero. A shorter initial trial supplies starting directions. The positive updates are compressed, retaining the columns of squared norm at least \(0.0002\). The two half-turn symmetries reduce this search to four blocks. Verification checks the full matrix without using a block assumption.

Run in a scratch directory with `root` set to the absolute checkout path and SciPy installed.

```sh
OPENBLAS_NUM_THREADS=1 python -B "$root/collar/discover.py"
```

The trial is written in the current directory. On the test system this regenerated the shipped witness byte for byte. Library choices can change numerical proposals. Each alternate witness needs an independent verification.


## A marked member of the longest edge orbit

Run the following separate comparison with the [marked witness](marked.npz).

```sh
OPENBLAS_NUM_THREADS=1 python -B collar/verify.py --marked
```

The [marked check](marked.txt) permits the four chords \( (0,9),(1,8),(2,11),(3,10) \) to reach **1.092**. The other 74 edges retain their upper bound 0.900. The same lower bounds, including the 0.97 condition on nonedges with one common neighbor, are required. The conclusion now holds for \(D\le 0.500\) or \(G\le 2.300\).

This includes the case of one long triangulation edge in the [last reference orbit](../local/MODES.md) after a label permutation taking it to \((0,9)\). To see the lower bounds in this application, take all the nonedges of the full triangulation. Exposure gives 0.903. Zero common neighbors gives 1.14 because every contact is an edge of the full triangulation. For a chord through 0.97, crossing any short triangulation edge gives two common contacts by the crossing result. If it crosses only the unique long edge, its two endpoints are opposite corners of the incident pair of triangular faces. The four perimeter sides are short, again giving two common neighbors. Thus no nonedge with only one common neighbor can be this short. These implications are for a **single** long edge. For several long edges one must supply the pair bounds separately.

The polynomial proof uses \(\eta=0.200\), weights 0.11 in the three lowest trial modes and 0.33 elsewhere, and 56 chord multipliers with the four designated edges omitted. The number of factor columns is 868. The numerical correction scaling is 0.502. The lower Gram bound at the marked radius is \( (28/3-0.125)/4>2.302 \). The optional discovery command accepts the same flag, with squared norm cutoff 0.0001 for compressed columns.

## A comparison allowing all twelve edges of the longest orbit

For the [transported contact graphs](../finish/README.md), a reference edge may be the other diagonal of a quadrilateral even if it is absent from the actual supporting triangulation. We can still apply one comparison in the common reference labels.

Let $a,b$ and $c,d$ be opposite pairs in such a contact quadrilateral, with lengths $u,v$. Its sides have lengths at most $.90$ and at least two distinct sides are shorter than $.85$, by the [supporting triangle inequality](../long/README.md) on the two actual supporting triangles. Consequently
$$
 \sqrt{(4-u^2)(4-v^2)}
 \ \ge\ (a+b)\cdot(c+d)
 \ >\ 4-.85^2-.90^2=2.4675.
$$
Both diagonal lengths exceed $.90$, so both are less than $1.447$. This estimate is independent of which diagonal belongs to the actual triangulation. The last rational comparison is checked in [transport.py](../transport.py).

Let $T_X$ be the 78-edge reference graph. In the orbit test the twelve reference chords longer than $.8$ but shorter than one may reach $1.447$. All other reference edges may reach $.90$. Nonedges with zero, one or at least two common reference neighbours have respective lower limits $1.14,.97,.90$. Indeed every contact lies in $T_X$. A nonedge of $T_X$ with at most one common reference neighbour cannot be a diagonal of a contact quadrilateral, since such a diagonal has two common contacts. The [common-contact](../long/README.md) and [crossing](../caps/CROSSING.md) estimates apply directly. For any other reference nonedge use only the absence of a contact. The geometric comparison also uses the global separation $.562$.

Under these pair conditions and stationarity, the [integer matrix verification](orbit.txt) proves
$$
 D\le .4657\quad\text{or}\quad G\le 2
 \quad\Longrightarrow\quad E(Y)>E(X)\quad\text{unless }D=0.
$$
Here $D,G$ refer to the displayed labelling of the reference graph. Apply the proof above with $\eta=.200$, radius $.4657$ and the 48 chord multipliers of [orbit.npz](orbit.npz). The numerical proposal used radius $.466$. The integer matrix includes 76 additional columns, including one for each of the 28 sphere constraints. In the Gram conversion $(28/3-.4657^2/2).4657^2>2$. Run

~~~sh
python -B collar/verify.py --orbit
~~~

The optional discovery script accepts the same flag in a scratch directory. The choice of optimization grids and the decomposition used in the search play no role in the final sign check.
