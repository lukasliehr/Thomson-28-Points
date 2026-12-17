# The 437 degree-five-and-six triangulations

**Conditional theorem.** Let $Y$ be a stationary configuration of 28 distinct unit charges of unordered Coulomb energy $E(Y)\le E(X)$, where $X$ is the [certified tetrahedral candidate](../local/candidate.py). Choose any triangulation $T$ of the convex hull, using only existing vertices. Suppose its degrees belong to $\{5,6\}$. If every hull edge including the added diagonals has chord at most **0.85**, then $Y$ is congruent to $X$ up to relabeling.

The following stronger restrictions on a possible noncongruent $Y$ hold before that last cutoff. The catalogue numbers are zero-based lines of [h6.txt](h6.txt). Put $m=\max_{e\in T}r_e$ and $L=\#\{e\in T:r_e>0.815\}$. After the permutation for that row in [replay.py](replay.py), define $G_X=\sum_{i<j}(Y_i\cdot Y_j-X_i\cdot X_j)^2$.

| Assumption | Rows allowed | Upper bounds on $G_X$, in row order | Lower bounds on $L$, in row order |
|---|---|---|---|
| $m\le0.92$ | 37, 40, 152, 221, 264 | 6.3, 6.4, 8.3, 6.5, 6.0 | 5, 3, 3, 2, 4 |
| $m\le0.90$ | 40, 221 | 6.4, 6.5 | 4, 2 |
| $m\le0.87$ | 221 | 2.285 | 5 |
| $m\le0.85$ | 221 before the local comparison | 1.273 | impossible after the local comparison |

These bounds are strict on $G_X$. The first row excludes the remaining 432 triangulations without choosing or branching on which of their edges lie in $(0.90,0.92]$. All five survivors share the same 66 edges of $X$ shorter than 0.81. The other changes are diagonal flips of its longest edge orbit. Each removed edge has reference chord about 0.813762 and the replacement about 1.062153. These numbers describe the reference geometry, while the actual chords of $Y$ can vary.

| Graph | Removed edges of $X$ | Added edges |
|---|---|---|
| 221 | none | none |
| 40 | $(0,9)$ | $(16,24)$ |
| 37 | $(0,9),(1,15)$ | $(16,24),(17,21)$ |
| 152 | $(0,14),(2,12)$ | $(16,20),(18,22)$ |
| 264 | $(0,9),(3,10)$ | $(16,24),(19,27)$ |

No statement here excludes other hull degrees or arbitrarily long hull edges. The local comparison still leaves a gap for $m>0.85$.

## Running the proof

From the reference directory, use `python -B maps/replay.py 3` on Linux. The worker count defaults to one. The parallel option uses fork and accepts up to four workers. Dependencies are Python with NumPy and python-flint, and a C++20 compiler supporting signed 128-bit integers. Run with assertions enabled. The packaged [integer factors](factors.npz) are sufficient without an optimizer. The [optional search](search/fit.py) demonstrates fitting or refining a single angular bound. For example, `python maps/search/fit.py 221 --width 850 --mu .015 --warm 850` uses SciPy and writes a trial factor to the temporary directory. The proof checker does not use this output.

The [recorded run](replay.txt) took [148.439 seconds](timing.txt) on Worldstream with three workers. A repeated 0.87 status line in the original log was removed from the driver after this run.

The surrounding proof supplies three inputs.

1. The [cap, separation and common-neighbor certificates](../caps/README.md) at $U=310.491543$ and [exposure](../caps/EXPOSURE.md) imply chords above 0.562, origin in the interior, every pair of chord at most 0.90 an exposed edge, and every pair in $[0.90,1.14]$ with a common 0.90 contact.
2. Radial projection gives a geodesic sphere triangulation in which [every 3-cycle is facial](../incidence/VALENCE.md). In fact for the widths used here, if a unit point lies in the small triangle of an edge 3-cycle then its dot with some vertex is at least $\sqrt{(1+2a)/3}$, where $a=1-0.92^2/2$. This exceeds $1-0.562^2/2$. Indeed, a convex combination of the three vertices has norm at least that square root, and a positive combination representing the direction can be scaled to a convex combination. A fourth vertex in the small triangle is impossible. The geodesic sides bound this triangle, so the interior is facial.
3. [The stationary local proof](../local/check.py) gives strict increase for noncongruent configurations with $G_X\le1.33$ and all chords above 0.562. The graph verifier calls the candidate constructor to enclose the reference dots. The local proof and the cap proofs are separate replays.

## Coverage independent of catalogue generation

A triangulation has 78 edges and 52 faces. Exactly 12 vertices have degree five, 16 have degree six. Start at a degree-five vertex, labeling its link cyclically 1 through 5. The complementary disk has this cycle as its boundary. The recursion in [cover.cpp](cover.cpp) maintains simple polygonal holes and a drawn graph. Select one oriented boundary edge of one hole. The next triangle on its inside has third vertex either new or already on this boundary. In the new case the edge is replaced on the boundary by two edges. In the old case, try all other boundary vertices, adding the necessary diagonals in the disk. An existing edge elsewhere cannot serve as a new diagonal in this disk. Each of the two remaining arcs cuts off a smaller hole unless it consists of one edge or closes a triangle. A newly cut triangle has no vertex on the open side by faciality of 3-cycles, since its other side already has vertices. This proves coverage inductively even when holes share vertices.

An edge cannot have three common neighbors. A vertex absent from every boundary is closed and must already have degree five or six. Any degree-six vertex has its final degree. The recursion enforces these necessary conditions and the two upper counts, then compares every completed rooted graph against the entire rooted catalogue. A root is an ordered triangle starting at a degree-five vertex. The cyclic link is recovered by crossing each edge to the unique second common neighbor. This labels the graph deterministically and records the full adjacency lists. The replay visits 2,104,952 nodes and matches 43,745 completed rooted codes, covering 437 catalogue rows. For provenance, the input list came from the 1,204,737 outputs of Plantri 5.8 with `-m5 -a 28`, retaining lines whose neighbor lists have length at most six.

## The graph lower bound

Let $r_{ij}=|Y_i-Y_j|$, $t_{ij}=1-r_{ij}^2/2$, and suppose $m\le w$. Use $[0.56,w]$ for all edges. A nonedge has chord at least 0.90 and at least 1.14 when there is no common neighbor in $T$. For $k>0$ common neighbors, write $a=1-w^2/2$ and $b=1-0.56^2/2$. Pair the sum of the endpoints with the sum of those neighbors. Cauchy–Schwarz gives
$$
t_{ij}\ge 2ka^2/(1+(k-1)b)-1 .
$$
Using any three is enough for the first pass when $k>3$. All intervals are closed enlargements.

For each Legendre degree $l$ form $Z_l=F_l^\top F_l/S^2$ from the proposed integer factors. The addition theorem implies $[P_l(t_{ij})]\succeq0$, so
$$
E\ge-\sum_l\operatorname{tr}Z_l+\sum_{i<j}\psi_{ij}(r_{ij}),
\qquad \psi_{ij}(r)=1/r-2\sum_l(Z_l)_{ij}P_l(1-r^2/2).
$$
The pair passes take scalar minima independently and exclude 85, 151 and 48 rows at degrees 8, 11 and 15. To compute a lower bound, multiply $\psi$ by $r$. On every subinterval the Bernstein coefficients of $r$ in degree $2d+1$ are positive. The ratio of polynomials is at least the minimum ratio of corresponding coefficients. [check_exclusions.py](check_exclusions.py) uses the expansion
$$
P_l(1-r^2/2)=\sum_{j=0}^l(-1)^j\binom lj\binom{l+j}j r^{2j}/4^j .
$$
Endpoints are rounded outwards in units $10^{-10}$. For a power $r^p$ on $[u,v]$, coefficient $i$ in degree $n$ is $\sum_q\binom iq\binom{n-i}{p-q}u^{p-q}v^q/\binom np$. Each table ratio is floored at scale $2^{25}$. For a negative multiplier subtract its absolute value in those units.

## Face terms, Gram penalties and long-edge counts

The remaining angular passes at width 0.92 exclude 148 more rows. For the other applications use the same derivation for
$$
E-\mu G_\tau+\gamma L,
\qquad G_\tau=\sum_{i<j}(t_{ij}-\tau_{ij})^2.
$$
Here $\tau$ encloses the appropriate reference dots to within $10^{-11}$, so $|G_X-G_\tau|<10^{-7}$. Absorb $-\mu G_\tau$ into the constant and the coefficients of $P_1,P_2$ using $t^2=(1+2P_2(t))/3$. Floor each updated coefficient in units $1/S^2$ and deduct $2/S^2$ per pair to cover signed polynomial values.

For each edge $e$ let $p_e(r)=B_{0e}v+6B_{1e}v^2$, $v=r-0.725$. Use signs $s_{fe}=+1,-1$ at the two incident faces in lexicographic order. The face traversal in [check.py](check.py) lists the triangular cycles, checks all 156 incidences, and orders edge variables opposite their corners. Keep the scalar nonedge bounds. For the edge sum and count add
$$
2\pi\sum_i h_i+
\sum_f\min_{[0.56,w]^3}\left[
\sum_{e\subset f}\left(\tfrac12\psi_e(r_e)+s_{fe}p_e(r_e)+\tfrac\gamma2\mathbf1_{r_e>0.815}\right)
-\sum_{i\in f} h_i\alpha_{fi}\right].
$$
The two transfers for each edge cancel. Spherical angles sum to $2\pi$ at every vertex, so the added angular terms cancel as well. If the checked value minus $U$ is $M$, then $M+\mu(R-10^{-7})>0$ at $\gamma=0$ forces $G_X<R$. At $\gamma>0$, a noncongruent stationary competitor must have $G_X>1.33$. Therefore $M+\mu(1.33-10^{-7})>\gamma(n-1)$ forces at least $n$ long edges. In particular at width 0.87 and graph 221, $\gamma=0.0035$, $\mu=0.015$ give a strict bound above four. These count inequalities do not require enumeration of length assignments.

## Rigor of face minima

For any corner $i$ with opposite product $t_i$, the spherical cosine rule gives $\cos\alpha_i=(t_i-t_jt_k)/\sqrt{(1-t_j^2)(1-t_k^2)}$. Put $D^2=1+2t_it_jt_k-\sum t_i^2$. Separate concavity shows $D>1/4$ on the entire edge cube by eight corner checks. For $S_0=\sum h_i\alpha_i$, differentiating in $r_i$ gives
$$
S_0'=r_i f/D,\qquad f=h_i-B(t_j+t_k)/(1+t_i)-V/(1-t_i),
\quad B=(h_j+h_k)/2,\quad V=(h_j-h_k)(t_k-t_j)/2 .
$$
Thus $S_0''=[f+r_i f'-r_i^2(t_i-t_jt_k)f/D^2]/D$. The coefficients may have either sign. Write $H=1$, $\delta=1/2$ for the checked bounds on magnitude and spread. The coefficients of $h_j,h_k$ in $B+V/(1-t_i)$ sum to 1 and are $(1\pm(t_k-t_j)/(1-t_i))/2$. Taking extrema at the endpoints of an interval of length $\delta$ gives
$$
|f|\le\delta\max\{1,(1+(b-a)/(1-b))/2\}+H\max\{1-2a/(1+b),2b/(1+a)-1\}.
$$
Direct differentiation gives $|r_i f'|\le2Hbw^2/(1+a)^2+\delta(b-a)/(1-b)$. Completing the square gives $r_i^2|t_i-t_jt_k|\le\max((1-a^2)^2/2,w^2(b^2-a))$. The univariate portion is $1/(2r)+R(r)$, with second derivative below 10 by rational Bernstein positivity of $r^3(10-R'')-1$. Combining these estimates in [check.py](check.py) gives pure second derivative ceiling $C=30$ through width 0.87 and $C=36$ through 0.92, for the smooth part.

[angles.cpp](angles.cpp) subdivides a grid of 2048 equal intervals per coordinate. On a cube of width $s$ the minimum of the smooth part is bounded below by the least corner value minus $3Cs^2/8$, by linear interpolation in each coordinate after subtracting the appropriate quadratic. The **discontinuous** length penalty is added separately at each coordinate's lower endpoint, rounded down, so even cubes crossing the jump are safe. Children share 27 corner values. The reported bound is the minimum over terminal cubes. Heuristic trial points and tolerances only control the decision to split a cube.

[fast.py](fast.py) computes the univariate grid at scale $2^{48}$ with rational FLINT arithmetic, compensates for every negative multiplier, and floors to $U_0=2^{28}$. For the angles use $h_i>0$ via $-h_i\alpha_i=h_i\arccos(-\cos\alpha_i)-h_i\pi$, so all multipliers on arccos are nonnegative and may be floored. For $h_i\le0$ use the original cosine. With $t_i=T_i/Q$, $Q=2\cdot10^6\cdot2048^2$, the cosine numerator is $QT_i-T_jT_k$, negated when required. For each denominator square root $\sqrt{Q^2-T_j^2}$ use its integer floor for positive numerators and floor plus one for negative numerators. Round this upper bound upwards at scale $2^{30}$. Interpolate lower Arb endpoints of arccos on a grid of spacing $2^{-16}$. The bracketing points are checked inside $[-.996,.996]$, where the second derivative in absolute value is below 1600. Deducting 13 units of $U_0$ covers the interpolation loss.

Pair factors use $S=2^{17}$, angular factors $2^{21}$, and $h,B$ use scale $10^{10}$. The full trace is bounded by $28\cdot24\cdot27(2\cdot2^{21})^2<2^{63}$. For angular nonedge tables the signed integer coefficients are first floored in units of $2^{10}$ and the dropped remainders charged against the absolute table bound $2\cdot2^{25}$. Each matrix product using those tables checks a row norm times the table bound below $2^{63}$. Final sums across pairs use Python integers. The C++ point calculation uses signed 128 bits for the divisions since $Q<2^{44}$. Three bounded edge entries and three weighted angles have combined magnitude at most $36U_0^2$. Interpolation and count adjustments add less than $3U_0^2$, leaving the result within signed 64 bits.
