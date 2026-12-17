# Charging a long edge to the two incident faces

**One quadrilateral.** If the $.90$ contact graph of a stationary configuration under $U=310.491543$ has precisely one quadrilateral and otherwise triangles, and a hull triangulation has two or more fours, then it has at most three sevens. The lower margin at two fours and four sevens exceeds $.00021996$. Here $L=1$ and the [incidence theorem](../incidence/README.md) already excludes eights.

**One pentagon.** For $p=1$ the same conclusion holds, even with other quadrilateral faces. The [incidence bound](../incidence/README.md) $n_4+2n_7+5n_8\le14$ already forces $n_8=0$ under the contrary hypothesis $n_4\ge2,n_7\ge4$. At two fours, four sevens and $L=8$, the margin exceeds $.000477$. More generally the [log](replay-one.txt) gives the upper limit on $L$ through which each degree profile is ruled out. The [filtered list](link-profiles.txt) applies just these tests to the [818 profiles](profiles.txt) from the marked-star argument. It leaves 751 profiles and 65 degree distributions. Rows with an eight pass through this calculation unchanged.

Run [one.py](one.py) from the package root after the incidence and separator proofs and the marked-star calculations. The flag "--quad" suffices for just the one-quadrilateral statement.

~~~sh
python3 -B profiles87/one.py
~~~

## Geometry and sector weights

Use the [link construction](../link/README.md) and its [cyclic words](../link/classes.py). Its proof of the word bounds uses the general separators, facial triangles and degrees 4 through 7. These still hold here whenever $n_8=0$. The upper bound on the longest edge in the original link table is not required for the combinatorial construction.

Give a degree-$d$ vertex the label $a=d-4$. In a face whose opposite side $i$ has chord $r_i$, denote the label of the corner by $a_i$, and the label across that side by $b_i$. Its code is $t_i=4a_i+b_i$. At corner $i$ take the sector description
$$
\big(a_i,\min(t_j,t_k),\max(t_j,t_k)\big).
$$
It is determined by the cyclic link at $i$, because one discards $b_i$. The list has 1,301 possible link words, 380 sector descriptions and 520 possible unordered triples of codes. Assign a weight $y$ to each sector in the lexicographically sorted list. On each face use the sum $Y$ of these three weights. At each vertex of label $a$ their sum over its entire link is bounded below by the minimum $B_a$ of the corresponding word sums.

## Direct face inequality

Each certificate consists of integers at scale $S=10^{13}$. Write
$$
H(r)=\sum_{l\ge1}h_lP_l(1-r^2/2),\quad g(r)=\tfrac12(1/r-H(r)).
$$
The positive-degree coefficients are nonnegative. Every nonedge has chord larger than $.903$ by [exposure](../caps/EXPOSURE.md), so its residual $2g$ contributes at least the certified constant $c$. The harmonic addition formula yields the lower bound $300c-14\sum_l h_l$ plus the sum of the three $g$ values in every triangle.

For $a<b$ choose a cubic transfer $T_{ab}(r)$ with no constant term in $r-.75$. Take $T_{ba}=-T_{ab}$ and $T_{aa}=0$. On a long edge joining labels $a,b$ use a nonnegative quadratic Bernstein multiplier $\mu_{ab}=\mu_{ba}$ on $[.90,1.092]$. Both collections are in lexicographic order, the former for distinct increasing labels and the latter including equal labels. The angle weights $\lambda_a$ are nonpositive. For $w=0,1,2$ long sides the certificate tests
$$
\sum_i \big(g(r_i)-T_{a_i b_i}(r_i)-\lambda_{a_i}\alpha_i\big)
-\sum_{i\text{ long}}\mu_{a_j a_k}(r_i)\frac{r_j^2+r_k^2-r_i^2}{r_jr_k}
+\delta_w+\epsilon_w\ \ge\ Y ,
$$
where $\alpha_i$ is the spherical angle and $(\delta_0,\delta_1,\delta_2)=(0,\ell,\phi)$. The entry "dual" gives the $y$ values. An edge contributes two opposite transfers. Since the multiplier uses the labels of its **endpoints**, the two values of $\mu$ are equal. The [signed-turn proof](../incidence/BOXES.md) makes the cosine subtraction legitimate. This couples the long edge to both triangles without testing their four other sides jointly.

The first row below applies only if $p=0$. The remaining two work for either value of $p$. Their two-long cost $\phi$ can be negative, so a central pentagon triangle can improve the global bound. Allowances are in millionths.

| Input | $\epsilon_0$ | $\epsilon_1$ | $\epsilon_2$ |
|---|---:|---:|---:|
| [one.json](one.json) | 7 | 110 | unused |
| [pent.json](pent.json) | 65 | 230 | 300 |
| [eight.json](eight.json) | 19 | 45 | 130 |

Under $n_8=0$ put $f=n_4$ and $s=n_7$. Summing gives
$$
E\ge300c-14\sum_l h_l+\sum_{a=0}^3 n_{a+4}(B_a+2\pi\lambda_a)
-\sum_{w=0}^2 N_w(\delta_w+\epsilon_w).
$$
The degree counts are $(f,12-2f+s,16+f-2s,s)$ and the face counts are $(52-2L+p,2L-2p,p)$. These expressions are affine in the counts. The checker floors $2\pi\lambda_a$ from the lower endpoint of an Arb enclosure. All final decisions use integer arithmetic.

## Continuous validation

A short side lies in $[.562,.90]$, a long one in $[.90,1.092]$. Group cases by the three corner labels and number of long sides, placing long sides first. For one long side the checker takes every possible code for that side. For two it takes every possible code for the unique short side. Sorting the other two codes preserves all cases by permuting the actual chords as well. If a pair of sides of the same kind has equal corner labels, both orders of the opposite codes are included before imposing an order on the lengths. The all-short case similarly includes all six permutations when the three labels agree. This gives 49 groups in the first test and 82 in the other two.

For any fixed triple of codes use the [shared interpolation argument](../incidence/BOXES.md). The bound on a pure second derivative includes 12 for $g$ by the polynomial test, the angular bound for the three chosen weights, the largest absolute transfer second derivative at either endpoint, and the sum of the applicable signed-turn derivative ceilings. At each corner the verifier maximizes the transferred amount plus $Y$ over all permitted patterns in the group. The resulting lower bound works for every fixed triple and hence throughout the box by the common derivative ceiling. The transfers are rounded upward by rational arithmetic. Edge half-residuals and angles use lower endpoints. The verifier obtains its leaf decisions without a numerical optimizer.

The optional discovery programs [warm_fit.py](warm_fit.py) and [pent_fit.py](pent_fit.py) optimize the harmonic, angle, transfer, turn and sector prices simultaneously, starting from the earlier "f24" data. They use HiGHS through highspy. From a scratch directory with the source paths intact, the fitting arguments were "2 4 20 1 3" for the first input and "2 4 20 2 3" and "2 4 20 8 3" for the remaining inputs. [pack_one.py](pack_one.py) takes an optimizer archive and an output path. The earlier table provides only initialization. All arithmetic tests read the new fixed coefficients.
