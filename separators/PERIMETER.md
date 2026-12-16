# The spherical polygon bound used in the separator test

Here is a short derivation for the perimeter range needed in this proof. It makes the calculation independent of any additional geometric theorem about extremal polygons.

Let $k\ge3$ and $0<p<2\pi$. A simple geodesic polygon on the unit sphere with at most $k$ sides and perimeter at most $p$ bounds a smaller disk of area at most
$$
 B_k(p)=2k\arcsin\!\left(\frac{\cos(\pi/k)}{\cos(p/(2k))}\right)-(k-2)\pi.
$$
Only $k=4,5$ are needed. All sides are shorter great-circle arcs.

## Reduction to a strict convex maximizer

Pick two points $a,b$ dividing the perimeter into two equal parts. Every point $x$ on the boundary satisfies $d(a,x)+d(x,b)\le p/2<\pi$, using spherical distances. Thus $x\cdot(a+b)>0$. Central projection from the sphere's centre onto a plane in this open hemisphere takes short arcs to segments. The smaller disk is the inverse image of the bounded region, and is contained in the spherical convex hull of the vertices. The extreme points of a simple plane polygon occur in boundary order, since alternating boundary connections would cross. The triangle inequality on successive boundary portions shows that replacing the polygon by this hull cannot increase the perimeter.

Maximize the area over convex polygons with at most $k$ vertices and perimeter at most $p$. One can take a converging subsequence of ordered vertex lists of a maximizing sequence, with the number of vertices fixed along the subsequence. Every side has length at most $p/2$ by the complementary path. The limit is a closed walk of length at most $p$ and lies in an open hemisphere by the same argument (the constant walk is immediate). Use this hemisphere for the whole tail of the subsequence. The plane convex hulls converge to the convex hull of the limit points. Area converges, for example by integrating the bounded spherical area density over the projected polygons, whose indicators converge away from the limit boundary. The limiting area is positive by comparison with a small triangle. An interior point of the limiting hull is interior for all sufficiently late polygons. The cyclic order around this point shows that the distinct limiting extreme vertices are visited in order. Keeping just those vertices gives perimeter at most $p$. Consequently a maximizing polygon exists and, after discarding redundant vertices, is strictly convex.

Suppose this maximizer has $m<k$ vertices. Insert the midpoint of a side and move it a distance $t$ normally outwards on the sphere. The perimeter increment is $O(t^2)$ and the area increment is positive to first order. For the latter, the oriented area of a small triangle with vertices $a,b,c$ along a minor arc and a small transverse perturbation is given by
$$
 2\arg(1+a\cdot b+b\cdot c+c\cdot a+\mathrm i\det(a,b,c)).
$$
The determinant has nonzero first derivative and the real part is positive at the unperturbed midpoint. If needed, first move a vertex off that side towards the interior along its angle bisector by $Ct^2$. The perimeter derivative in this direction is $-2\cos(\alpha/2)<0$ at an interior angle $\alpha<\pi$. A sufficiently large fixed $C$ thus maintains the perimeter bound and costs only $O(t^2)$ in area. Strict convexity at the old vertices is preserved for small $t>0$. This contradicts maximality. Therefore $m=k$.

## First variation at a vertex

Give the boundary positive orientation. At a vertex $x$ let $u,v$ be the incoming and outgoing neighbours, $a=d(x,u)$, $b=d(x,v)$, and $w,z$ the unit tangent directions from $x$ to $u,v$. Put $Jt=x\times t$. The perimeter and area gradients at $x$ are
$$
 \nabla_x P=-(w+z),\qquad
 \nabla_x A=\tan(a/2)Jw-\tan(b/2)Jz .
$$
For the second identity, replacing $x$ by $x'$ changes the oriented area by the sum of the signed areas of $(u,x',x)$ and $(x',v,x)$. Differentiation at $x'=x$ in the preceding area formula gives $(x\times u)/(1+x\cdot u)-(x\times v)/(1+x\cdot v)$.

Since $0<\alpha<\pi$, both gradients are nonzero. Thus the perimeter constraint is active, and at a maximum the two gradients are proportional with the same multiplier at every vertex. Taking their products with $w-z$ gives
$$
 (\tan(b/2)-\tan(a/2))(Jw\cdot z)=0 .
$$
It follows that $a=b$. Now the ratio of the two norms is $\tan(a/2)\tan(\alpha/2)$. All sides therefore have length $p/k$ and all angles agree.

The rotation taking an ordered edge to the next takes the entire boundary to its cyclic successor, by equality of the lengths and oriented turns. It fixes the direction of the vertex sum, which is nonzero by the hemisphere condition. The vertices are on a circle about this axis and are traversed in convex order, so consecutive azimuths differ by $2\pi/k$. Bisect a central sector to obtain the spherical right triangle with $\sin(\alpha/2)=\cos(\pi/k)/\cos(p/(2k))$. Spherical excess gives $B_k(p)$ as stated.

In [the pentagon calculation](README.md#the-perimeter-constraint), $p=5x$ with $x$ the mean arc length. Thus the half area is bounded by $5(\arcsin(\cos(\pi/5)/\cos(x/2))-3\pi/10)$, exactly the function used there.
