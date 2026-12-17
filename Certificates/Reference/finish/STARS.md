# Four six-triangle fans in the remaining problem

This is a further analytical reduction for the [open boxes](boxes.txt). The numerical bounds in [the final ledger](scores.txt) do not require any gain from this reduction.

## Common variables

Write $T_X$ for the candidate triangulation in its coordinate numbering. The [transport check](../transport.py) proves that the actual hull has this triangulation in every remaining case. There are four vertices $c\in\{0,1,2,3\}$ and twelve edges $cb$ from these centres with two opposite vertices of degree five. Each such pair of triangles uses a different diagonal $uv$ outside $T_X$. They consume 24 distinct triangles altogether, six around each centre. The three pairs $uv$ at one centre are the three pairs on a set of three neighbours. In particular every chord from either $c$ or $b$ to either $u$ or $v$ is short. Such a chord has an endpoint of degree five, so it cannot be one of the marked edges.

## Eliminate twelve independent minimizations

Let $t=c\cdot b$, $p_w=c\cdot w$, $q_w=b\cdot w$ for $w=u,v$, and define
$$
 D_w=1-t^2-p_w^2-q_w^2+2tp_wq_w.
$$
The exact product across the two triangles is
$$
 z=u\cdot v=
 \frac{p_up_v+q_uq_v-t(p_uq_v+q_up_v)-\sqrt{D_uD_v}}{1-t^2}.
$$
Indeed, the projection onto $\operatorname{span}(c,b)$ uses the inverse of the two-by-two Gram matrix. The squared length perpendicular to that plane is $D_w/(1-t^2)$. The two perpendicular components have opposite signs. The origin is inside the hull, so radial projection gives a triangulation of the sphere in which these two triangles are on opposite sides of the common great-circle edge. Separation and the upper hull chord bound give $1-t^2>0$. The supporting-plane condition gives $D_w>0$.

For fixed harmonic factors and angle transfers, let $A_{cbu}$ and $A_{cbv}$ be the **functions** on the two triples of side lengths from the [angular inequality](../single/README.md), before taking minima. Let $B_{uv}$ be the residual function of the inner product on the pair $uv$. In the existing bound this group contributes
$$
 m_0=\min A_{cbu}+\min A_{cbv}+\min B_{uv}.
$$
One may replace it by the minimum of
$$
 A_{cbu}+A_{cbv}+B_{uv}(z)
$$
over just five chord variables, requiring the same value of $|c-b|$ on both triangles, the displayed product identity, $z$ in the allowed nonedge interval and both support tests. Also impose the signed turn across $cb$ directly. The new infimum is at least $m_0$, since each summand separately exceeds its old lower bound. This argument works simultaneously at all twelve edges because their triangles and paid nonedges are distinct. It leaves 28 other triangles and 288 other nonedges. Signed transfers on the remaining shared sides still cancel in the full expression.

A rigorous finite test for a proposed improvement $\epsilon$ only needs to examine boxes where both triangle prices can be within $\epsilon$ of their individual lower bounds. Otherwise the three independent bounds already prove the claim. For a retained pair of boxes intersect the shared chord intervals. Discard an empty intersection, then enclose the displayed $z$ by interval arithmetic. Intersect its range with the existing nonedge interval. On a nonempty result reprice $B_{uv}$ by its one-dimensional Bernstein table. On a box with a nonpositive lower enclosure for a radicand one can intersect with the proved determinant interval before taking roots. Keep a proposed improvement only after proving the lower bound on every retained box. The numerical search need not run again to use this test.

## Join the three pairs at one centre

List the three degree-five neighbours as $u_0,u_1,u_2$ in cyclic order, with $b_i$ between $u_i$ and $u_{i+1}$, indices modulo three. Partition the ranges of $|c-u_i|$ into closed intervals. For the two triangles at $cb_i$ let $C_i(a,b)$ be a certified lower bound from the five-variable test conditional on the interval indices $a,b$ for the two successive centre chords. Then
$$
 \min_{a,b,d}\big[C_0(a,b)+C_1(b,d)+C_2(d,a)\big]
$$
is a lower bound for all six faces and all three opposite pairs together. The same index has to occur on both sides of each shared chord. This finite minimum also permits discarding combinations whose enclosures for the sum of the six central angles omit $2\pi$. One must keep enclosures covering all configurations represented by an entry if using that extra test.

The degree-six link, the five-variable identity and this cyclic minimum are exact. The [terminal proof](../closure/README.md) instead uses piecewise affine weights and does not require this improvement.
