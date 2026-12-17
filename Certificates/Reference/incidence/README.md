# Degree bounds and incidence counts for 28 charges

Use unordered Coulomb energy and $U=310.491543$. Apply the [geometric checks](../caps/README.md) first. These results hold for every stationary configuration with $E\le U$, hence for a global minimizer. No generic position or symmetry is required. Write $T$ for any triangulation of the hull and $H$ for the graph joining all pairs with chord at most $.90$.

| Quantity | Certified restriction |
|---|---|
| Hull triangulation $T$ | 4-connected. Every triangle has a chord shorter than $.89$. All degrees are 4 through 8. Degree 8 requires at least two incident chords longer than $.90$. |
| Contact graph $H$ | 3-connected with strictly convex spherical faces of 3, 4 or 5 sides. Every degree is 3 through 7. |
| Long edges $L=78-\lvert E(H)\rvert$ and pentagons $p$ | $L\le9$, $p\le1$. If $p=1$ then $L\le8$. |
| Degree counts $n_i$ in **$T$** | $n_8\le2$, $\delta=n_4+n_7+3n_8\le9$, $n_4+2n_7+5n_8\le14$. If $p=1$ then $\delta\le7$. If $L=0$ then $\delta\le8$. |
| Global energy | $E_{\min}>310.40156$ |

[profiles.txt](profiles.txt) contains 927 necessary rows $(n_4,n_7,n_8,L,p)$ with 75 different hull degree profiles. The separate restriction $n_4\le6$ leaves 919 rows and 74 hull profiles. Filtered counts are upper bounds. The table does not claim realizability of any particular profile.

Run these five commands with Python assertions enabled after the cap checks. The [log](replay.txt) records one run using NumPy and python-flint. Numerical optimization is outside the replay.

~~~sh
python3 -B incidence/three.py
python3 -B incidence/triangle.py
python3 -B incidence/sector.py
python3 -B incidence/star.py
python3 -B incidence/count.py
~~~

The [trivalent calculation](VALENCE.md) proves the minimum degree and 4-connectivity. The [supporting triangles and semicircles](GEOMETRY.md) give the cutoffs, face structure and strict convexity. The two remaining tests are described below. Both use the same [dyadic interpolation and signed turn bounds](BOXES.md). The marked star calculation uses only 4-connectivity, support, separation and exposure. The count calculation uses all preceding tests.

## Two marked-star certificates for all large degrees

Fix a root $X$ of hull degree $d$. Order its neighbours around the link. A spoke is long if its chord exceeds $.90$. Let $k$ count long spokes, and let $e$ count cyclic pairs of consecutive long spokes. The wedge counts by their number $j=0,1,2$ of long spokes are
$$
m_j=(d-2k+e,\ 2(k-e),\ e)_j .
$$
For $0<k<d$, $\max(0,2k-d)\le e\le k-1$. The endpoints $k=0,d$ force $e=0,d$ respectively.

Use classes 0, 1, 2, 3 for short neighbours, long neighbours, non-neighbours and the root. Their sizes are $N=(d-k,k,27-d,1)$. Write $N_{ab}$ for pair counts, $N_aN_b$ for distinct classes and $\binom{N_a}2$ for the same class. All data in [star8.json](star8.json) and [star9.json](star9.json) use scale $10^{11}$. Put
$$
H_{ab}(r)=\sum_{l>0}(F_l^\top F_l)_{ab}P_l(1-r^2/2).
$$
The addition formula gives nonnegative squares for the sums of features weighted by each row of $F_l$. For $a,b<3$ put $R_{ab}(r)=1/r-H_{ab}(r)-B_{ab}$ and $V_a(r)=1/r-H_{a3}(r)$. Using the squares gives
$$
 E\ge \sum_{a\le b<3}N_{ab}B_{ab}
 -\frac12\sum_a N_a H_{aa}(0)
 +\sum_{Y\ne X}V_{a_Y}(|X-Y|)
 +\sum_{\{Y,Z\}\not\ni X}R_{a_Ya_Z}(|Y-Z|).
$$
The six $B$ entries use increasing upper triangle column then row. After rescaling, subtract $.000002$ from each $B$ and from the first parameter $m$, and $.00015$ from each of the three target entries $A_j$. The second parameter $g$ is nonnegative.

On non-neighbours $V_2\ge m$ since every short pair is an edge of $T$. Every residual off the link is nonnegative. For pairs of nonconsecutive neighbours, this check can start at $.90$ since an edge between them would create a nonfacial 3-cycle. Other checks start at $.562$.

In a wedge with spoke lengths $r,s$, classes $a,b\in\{0,1\}$, rim length $w$ and spherical angle $\alpha$ at $X$, the code verifies
$$
\frac{V_a(r)+V_b(s)}2+R_{ab}(w)+g\alpha
-a\,\mu(r)C(r;s,w)-b\,\mu(s)C(s;r,w)\ge A_{a+b}.
$$
Here $C(r;s,w)=(s^2+w^2-r^2)/(sw)$ and $\mu$ uses the three nonnegative quadratic Bernstein coefficients in "lam" on $[.90,1.092]$. The [signed turn argument](BOXES.md) makes the subtracted terms nonnegative in aggregate before subtraction. Every link edge occurs once, each spoke has multiplicity two, and the angles sum to $2\pi$. Thus
$$
 E\ge\sum_{a\le b<3}N_{ab}B_{ab}-\frac12\sum_a N_aH_{aa}(0)
 +(27-d)m+\sum_j m_j A_j-2\pi g .
$$
[star.py](star.py) takes the better of these two inequalities for each of the 1,719 cases with $9\le d\le27$, or $d=8,\ k<2$. All exceed $U$. In particular the contact degree is at most 7.

## Angular charges by role in the hull triangulation

Let $q$ and $p$ count quadrilateral and pentagonal faces of $H$. There are 78 hull edges, of which $L=q+2p$ are long, and 300 pairs outside $T$. Each of its 52 faces has $w=0,1,2$ long sides. In this order their counts are
$$
(f_0,f_1,f_2)=(52-2L+p,\ 2L-2p,\ p).
$$
This follows by lifting each quadrilateral and pentagon as in [the polygon argument](GEOMETRY.md).

Each [certificate](fees) in [count.py](count.py) gives a separate bound. Coefficient units are $10^{-13}$. Put
$$
H_*(r)=\sum_{l\ge0} h_lP_l(1-r^2/2),\qquad R(r)=1/r-H_*(r),\qquad
B_*=378h_0-14\sum_{l>0}h_l.
$$
Since every positive-degree weight is nonnegative, the addition formula gives $E\ge B_*+\sum R$. Now assign each corner a role according to its triangle. List sides opposite the corresponding corners, long sides first.

| $w$ | Roles in corner order |
|---|---|
| 0 | $0,0,0$ |
| 1 | $1,2,2$ |
| 2 | $4,4,3$ |

A label row gives five constants $c_i$, an angle coefficient $\beta\le0$, and $b\ge0$. At a corner of role $i$ with spherical angle $\alpha$ and incident spokes $x,y$, take the maximum over label rows of
$$
 c_i+\beta\alpha+\sigma_w b(F(x)+F(y)),\qquad
 F(x)=\max(.70-x,0)^2,\quad \sigma_0=1,\quad \sigma_1=\sigma_2=-1 .
$$
The checker shows that each triangle’s three corner maxima sum to at most the following expression.
$$
\sum_{r\ {\rm side}}R(r)+\epsilon_w+
\sum_{r\ {\rm long}}\left[-\mu(r)C(r;x,y)+(2w-3)T(r)
 +\kappa G(r)\big(\tau+r^2-2(x^2+y^2)\big)\right]. \tag{1}
$$
In the long-side sum $x,y$ denote the two other sides. The three allowances $\epsilon_w$ are in millionths in the code. $T,\mu$ use nonnegative quadratic Bernstein coefficients from "transfer" and "mu", $\kappa\ge0$ is "opp", $\tau=1.10$ and $G(r)=1-((1.092-r)/.192)^5$.

The signed cosine terms sum to a nonpositive quantity. A long edge is either between two triangles of type 1, giving $-2T(r)\le0$, or between types 1 and 2, giving exact cancellation. For the last term, let $r'$ be the opposite chord across $r$. The four perimeter sides $s_i$ satisfy $r^2+(r')^2\le\sum_i s_i^2$ by the Euclidean quadrilateral identity. Thus the two contributions, divided by two, sum to at most $\kappa G(r)(\tau-(r')^2)$. These opposite chords are distinct pairs outside $T$. They are the other diagonal of a quadrilateral, or the two diagonals $13,24$ of a pentagon whose chosen fan diagonals are $02,03$. Open diagonals lie inside their polygon, preventing repetitions between polygons.

For every pair outside $T$, the two checks are $R(r')\ge-10^{-7}$ and $R(r')\ge\kappa(\tau-(r')^2)-10^{-7}$. Since $0\le G\le1$, use their convex combination on each opposite chord and the first bound elsewhere. This pays for all last terms of (1) at cost $300\cdot10^{-7}$.

## Coupling counts around vertices

At a vertex of hull degree $d$ again let $k$ count long spokes and $e$ count consecutive pairs of long spokes. Each such pair is a different pentagon fan at its root. Let $a$ count occurrences of role 1 and $s$ count occurrences of role 4. Every occurrence of role 4 uses a separate long spoke which is not part of a consecutive pair at this vertex. This follows from the dual path description of the deleted edges. Therefore $2e+s\le k$ and $e+s\le p$. The count of the five roles, in order, and the number of incident contact polygons of size at least four are
$$
K=(d-2k+e-a,\ a,\ 2(k-e)-s,\ e,\ s),\qquad g=d-k-K_0.
$$
Enumerate all nonnegative choices with $4\le d\le8$, $k\le d-3$, $k\ge2$ if $d=8$, and $K_i\ge0$.

Choose one label for the whole vertex, requiring $b=0$ if $g>1$. The hinge terms sum to a nonnegative amount. In the case $g=1$ the polygon has two short boundary spokes whose terms cancel against neighbouring triangles, and every long spoke has $F=0$. Since the angles sum to $2\pi$, the total of corner maxima at that vertex is at least
$$
A(K)=\max_{\text{eligible labels}}\big(K\cdot c+2\pi\beta\big).
$$
For four arbitrary rates $(r_k,r_e,r_a,r_s)$ let $M_d$ be the minimum over the enumerated choices at degree $d$ of
$A(K)-r_k k-r_e e-r_a a-r_s s$.
Their global incidence totals are $2L,p,2L-2p,2p$, respectively. Summing (1) yields
$$
2E\ge 2B_*-600\cdot10^{-7}-\sum_w f_w\epsilon_w
 +\sum_d n_d M_d+2L r_k+p r_e+(2L-2p)r_a+2p r_s . \tag{2}
$$
This formula respects the joint incidence totals without enumerating every possible star assignment. The label shifts can be chosen independently at different vertices because (1) was checked for the maximum at each corner.

By Euler, $n_5=12-2n_4+n_7+2n_8$ and $n_6=16+n_4-2n_7-3n_8$. Enumerate all nonnegative profiles. The first use of (2) checks every one at $(L,p)=(4,2)$ with nonnegative slopes in $L,p$, so $L\ge2p$ excludes $p\ge2$. The next checks $L=10$ at $p=0,1$ with positive slope in $L$. Hence $L\le9$. Now enforce $e+s\le1$ and $L\ge n_8$, the latter because each eight-valent vertex has at least two long spokes. The code varies the four rates using the last dual entry of each certificate and the three extra rows in [planes.json](planes.json). These parameters are free choices in (2). The solver objectives and the remaining discovery metadata are not needed for validity.

For each remaining profile take the maximum of the verified lower bounds. Taking the minimum of these maxima gives the stated unconditional lower bound by applying the calculation to a global minimizer. Rounded console values are informational. The assertions compare the rational bounds and the exact list of surviving profiles.

## Sources and optional discovery

The three-cap proof adapts the 25-point valence method. The marked triangle, semicircle and angular checks adapt the 27-point fan, global, geometry3 and narrow calculations. Here the star comparison uses two sets of certified factors over the full range of degrees. The count comparison uses five hull roles with simultaneous prices on the four independent incidence counts above. The [search scripts](discover) use SciPy, NumPy, Clarabel and CVXPY. They fit samples, then add points near numerical violations. Run them in a scratch directory with the source paths intact. Coefficients and stopping times can vary across platforms. The proof uses only the stored rational data and their continuous verification.

For the nine angular proposals, the command in the scratch directory is

~~~sh
python3 -B "$N28/incidence/discover/envelopes.py" pent=2 eight=2 long=10 mix=10 defect=10 detail=14 joint=14 rare=10 all=0
~~~

Here `$N28` denotes the reference directory in the shell. The "all" fit explores an additional coefficient and retains a proposal only if that coefficient is zero. Its eventual checker is exactly the same as for the other eight bounds. The plane search reads the certificates under the reference directory. Every solver is dispensable after obtaining the saved data.
