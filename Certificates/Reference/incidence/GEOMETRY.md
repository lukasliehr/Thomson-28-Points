# Triangles, contacts and polygons

Use the [cap and marked point bounds](../caps/README.md) for a stationary configuration of unordered energy $E\le U=310.491543$. Distinct charges have chord above $.562$. Every support height exceeds $.838$, so cofacial chords are below $1.092$. The contact graph $H$ joins all chords at most $.90$. Its edges are strictly exposed. Let $T$ triangulate the hull by adding any choice of noncrossing diagonals in flat facets, with no new vertices. The origin is interior and the radial projection is a geodesic triangulation. By the [three-cap argument](VALENCE.md) every 3-cycle in $T$ is facial. The estimates below apply to every choice of $T$.

## The shortest chord in a supporting triangle

[triangle.py](triangle.py) shows that three distinct points in a common supporting plane always include a pair at distance below $.89$. This adapts the three-mark argument of the 27-point fan calculation.

Assume all three distances are at least $d=.89$. Write $n$ for the outward unit normal, $h$ for the height, $R^2=1-h^2$, $e=1-d^2/2$. Each central circular gap is at least $\alpha=2\arcsin(d/(2R))>\pi/2$, and their sum is $2\pi$. Thus $h\le\sqrt{1-d^2/3}<.858$, and no gap exceeds $2\pi-2\alpha<\pi$. For each of the three marked pair products $t$ we have

$$
1-4(1-e)+2(1-e)^2/(1-h^2)=h^2+R^2\cos(2\alpha)\le t\le e.
$$

The mean of these products is at least $t_0=(3h^2-1)/2$ by taking the norm of the sum of the three points.

Use $p_l,B_m,Y_l$ as in the marked point bounds. For each marked point $x$ and each $l>0$ with $p_l>0$, set
$$
v_x=n-hx+i(x\times n),\qquad
W_{lk}(x)=\Re\,\partial_\epsilon^k Y_l(x+\epsilon v_x)\big|_{\epsilon=0}.
$$
The polynomial extension in the addition formula applies since $x\cdot v_x=v_x\cdot v_x=0$. On a unit vector $y$, put $u=x\cdot y,\ z=n\cdot y$. The evaluations are
$$
F_{lk}(u,z)=P_l^{(k)}(u)A_k,\qquad
A_0=1,\quad A_1=z-hu,\quad A_{k+1}=2A_1A_k-R^2(1-u^2)A_{k-1}.
$$
Indeed $A_k=\Re(v_x\cdot y)^k$. At $y=n$ they are $R^{2k}P_l^{(k)}(h)$. At the same mark the vectors are orthogonal with squared norms
$d_{lk}=R^{2k}(l+k)!/((l-k)!(1+\mathbf1_{k>0}))$.
This follows by differentiating $P_l(1+2R^2\epsilon\delta)$ for the line and its conjugate, and $P_l(1)$ for the same line twice. At a different mark $x'$ with $x\cdot x'=t$, the mutual product is
$$
D_{lkj}(t)=
\Re\left[(h(1-t)+i\sqrt{(1-t)(1+t-2h^2)})\partial_u+R^2\partial_z\right]^j
 F_{lk}(u,z)\big|_{(t,h)}.
$$
This is obtained by substituting $y=x'+\delta v_{x'}$ in the evaluation, holding the displayed coefficients fixed under differentiation. The square root only occurs with even powers after taking real parts.

Use the combined shift
$Q_l=q_lY_l(n)+\sum_{x,k}b_{lk}W_{lk}(x)$,
where $0\le k\le\min(5,l-1)$. Its square cost $\sum_l |Q_l|^2/(2p_l)$ is the mean over the three products of
$$
C(t)=\sum_l\frac{q_l^2+6q_l\sum_k b_{lk}R^{2k}P_l^{(k)}(h)+3\sum_kb_{lk}^2d_{lk}
 +6\sum_{k,j} b_{lk}b_{lj}D_{lkj}(t)}{2p_l}.
$$

Add the first variation for marked velocities $c(n-hx)$. With $r=|x-y|$ and $u=1-r^2/2$, the checker verifies
$$
1/r+c(z-hu)/r^3+\sum_l(q_lP_l(z)/3+\sum_k b_{lk}F_{lk}(u,z))>m
$$
on the entire rectangle $.562\le r\le2,\ -1\le z\le h$. There are 75 such incidences with 25 free points. Completing the squares on the free points gives $E-U$ greater than the mean of
$$
B_{25}-U+75m+3(1+ch)(2-2t)^{-1/2}-C(t).
$$
The last expression exceeds $1.3(t-t_0)$ throughout the required range. Its mean must therefore be positive, contrary to the hypothesis.

The first integer of each row of [triangle.json](triangle.json) is $10^4h$. The remaining entries are $c,m$ and then each $q_l$ followed by its $b_{lk}$ in increasing indices, scaled by $10^{16}$. Interpolate linearly in height. Reduce $m$ by $.00020$ on intervals starting below $.850$, by $.00015$ on those starting from $.850$ to below $.855$ and by $.00011$ on the last one. Multiply the first inequality by $r^3$ and put $z=-1+(1+h)w$. For the second, the lower endpoint on $t$ increases with $h$, so use the left height endpoint. Replace $(2-2t)^{-1/2}$ by its degree-seven Taylor polynomial about $e$, justified by the positive eighth derivative and $1+ch>0$. Both checks use exact rational multivariate Bernstein coefficients on the transformed unit cubes. The code rounds downward at scale $2^{44}$ and bisects by downward-rounded de Casteljau averages. Every initial magnitude is below $2^{61}$, so signed 64-bit addition is safe. Every accepted box has strictly positive lower coefficients.

## No empty open tangent semicircle

Suppose a tangent unit vector $a$ at $x$ has $v=a\cdot y\le0$ on every contact of $x$. Put $t=x\cdot y=1-r^2/2$, $T=1-t^2$. The [sector checker](sector.py) uses the negative of a harmonic shift with evaluations
$$
L=\sum_l\left[b_{l0}P_l(t)+b_{l1}P_l'(t)v+
 b_{l2}P_l''(t)(2v^2-T)\right].
$$
The norm factors are as above with $R=1$, using the tangent direction $a$. The velocity at $x$ is $-ca$. The test proves $1/r-cv/r^3-L>m$ for $-\sqrt T\le v\le0$ on the short interval and $|v|\le\sqrt T$ above $.90$. Its energy consequence is
$$
E>B_{27}+27m-\sum_{l,k}\frac{b_{lk}^2(l+k)!}{2p_l(l-k)!(1+\mathbf1_{k>0})}>U.
$$
The [integer data](sector.json) in units $10^{-14}$ contain $m,c$ then the $b_{lk}$ in lexicographic order for $l>0,\ p_l>0$ and $0\le k\le\min(l,2)$.

After multiplication by $r^3$ the proposed strict difference becomes $A-Bv+Dv^2$. Check $A>0$. On a short interval with $B>0$, a negative endpoint is safe if $A+DT>0$ or $(A+DT)^2<B^2T$, and the minimum is at an endpoint. In the general test check both endpoints by $A+DT>0$ and $(A+DT)^2>B^2T$. Interior minima are handled by requiring at least one of $4AD>B^2$, $B^2>4D^2T$, $D\le0$. These conditions use rational Bernstein subdivision.

## Removing the long edges

Every deleted edge of $T$ has chord in $(.90,1.092)$, hence a two-contact detour by the common-neighbour check. Its detour is facial. In the dual subgraph of deleted edges, each edge therefore has at least one endpoint of degree one. The shortest-side result bounds dual degree by two. Thus each component is an isolated triangle, two triangles sharing an edge or a path of three triangles. A path of three triangles cannot have the same new vertex in its two ears. That would give a $K_4$ in $T$, impossible since all four triangular cycles would be facial. Consequently contact faces have simple boundaries of size 3, 4 or 5. Each quadrilateral lifts to two triangles, each pentagon to a three-triangle fan. The contact graph is connected by the detours.

Every sector in a contact link is strictly below $\pi$ by the semicircle check, and there are at least three contacts. Each face fits in an open hemisphere. Indeed, any two boundary vertices are within two steps and have product at least $2(.595)^2-1$. Each boundary vertex has positive product with the sum of all the boundary vertices, using the stronger $.595$ for its two neighbours. The lifted triangles are in the same hemisphere. Central projection shows the simple boundary is a strictly convex polygon. Any open diagonal is interior and therefore cannot be a contact.

Simple facial cycles imply 2-connectivity. If deleting $x,y$ disconnects $H$, each component must be adjacent to both. A transition in the cyclic list at $x$ between two components must cross a face containing $y$, since otherwise the rest of that facial cycle connects the two neighbours. If $xy$ is absent, two distinct such faces would both contain the open diagonal $xy$ in their interiors. If $xy$ is present, consider the linear list after removing its place in the cycle. A transition there would force a face with $xy$ as an interior diagonal. Both alternatives are impossible. This proves 3-connectivity.
