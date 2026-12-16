# Verifying the angular inequalities

[boxes.py](boxes.py) is shared by the marked star and count checks. Both the endpoints and evaluations in all univariate sign tests are rational. Bernstein coefficients are rounded down at scale $2^{70}$ and de Casteljau subdivisions round averages down. Strictly positive coefficients close a box.

A hull triangle has chords $r_i$, ordered opposite the spherical angles $\alpha_i$. The two tested intervals are $[u,v]=[.562,.90]$ and $[v,z]=[.90,1.092]$. Let
$$
t_i=1-r_i^2/2,\quad D^2=1+2t_0t_1t_2-\sum_i t_i^2,\quad
\cos\alpha_i=\frac{t_i-t_jt_k}{\sqrt{(1-t_j^2)(1-t_k^2)}}.
$$
Here $D$ is the absolute determinant. Its squared minimum on a box occurs at a corner by separate concavity in the $t_i$. The checker obtains a positive lower bound $d$ for $D$ from these corners, subdividing if needed. The height $h\ge h_0=.838$ gives two possible geometric discards.

* The Gram matrix minus $h_0^2\mathbf1\mathbf1^\top$ is positive semidefinite by projecting off the normal at height $h$ and adding $(h^2-h_0^2)\mathbf1\mathbf1^\top$. Hence the distances are realized by three vectors of length $R=\sqrt{1-h_0^2}$. Pair one with the sum of the others to obtain
$$
4R^2-r_j^2-r_k^2\le2R\sqrt{4R^2-r_i^2}.
$$
Use a lower endpoint on $r_i$ and upper endpoints on $r_j,r_k$.
* The plane circumradius and area identity gives $D=h r_0 r_1 r_2/(2\sqrt{1-h^2})$. Thus $F=D^2-h_0^2r_0^2r_1^2r_2^2/(4R^2)\ge0$. Every pure second derivative has absolute value below 6. Indeed, $(D^2)''=2(t_i-t_jt_k-r_i^2)$ and $|t_i-t_jt_k|<.70$, while $2h_0^2 z^4/(4R^2)<1.70$. The upper endpoint interpolation error is at most $18w^2/8$ for maximum side width $w$. The integer test clears the denominator $8(1000N)^6(1000^2-838^2)$.

## The signed turn at a hull edge

On a side of length $r$ with other two sides $x,y$ let $C=(x^2+y^2-r^2)/(xy)$. This equals twice the cosine of the opposite **Euclidean** angle $\theta$. The two values of $C$ across an edge of $T$ sum to a nonnegative number, including at a flat diagonal. In fact, for the edge $XY$, a supporting normal can be scaled to $X+Y+\rho n$, with $n$ a unit normal to $X,Y$. The scaling is positive because the supporting height is positive. For either opposite vertex $Z$, support says $(x^2+y^2-r^2)/2\ge\rho\,n\cdot Z$. Divide by $|n\cdot Z|$ and add, using opposite signs. Since
$$
|n\cdot Z|\sqrt{1-(X\cdot Y)^2}=D=hxy\sin\theta,
$$
the two $\cot\theta/h$ sum to a nonnegative number. By the sine law,
$$
\cot\theta/h=\cos\theta/\sqrt{1-r^2/4-\cos^2\theta}.
$$
The function on the right is odd and strictly increasing in $\cos\theta$, giving the stated claim.

The checker uses $-\mu(r)C$ on long sides with a common nonnegative quadratic Bernstein multiplier on $[v,z]$. Let $M_j$ bound the absolute $j$th derivative of $\mu$. Differentiating twice in $r$ gives the absolute bound
$$
[M_2(2z^2-v^2)+4zM_1+2M_0]/u^2 .
$$
For either other variable use $2M_0(z^2-u^2)/u^4$. These are the two terms in "mu_bound". At corners the multiplier rounds down except that a negative multiplying factor requires it to be increased by one rounding unit.

## Pure second derivatives of angles

For a single spherical angle, differentiate in $r_i$. Its first derivative is $r_i f/D$, with $f=1$ for $\alpha_i$ and $f=-(t_k-t_it_j)/(1-t_i^2)$ for $\alpha_j$, exchanging $j,k$ for the remaining case. Hence
$$
\alpha''=\big[f+r_if'-r_i^2(t_i-t_jt_k)f/D^2\big]/D.
$$
The products are in $[.40,.843]$, so $|f|<2.5$ and $|r_i f'|\le 2(.843+2\cdot .843\cdot 2.5)/(1+.4)<7.3$. This proves the marked star ceiling $10/d+2.1/d^3$.

The count test uses a tighter estimate for the weighted sum $S=\sum_j\beta_j\alpha_j$ with nonpositive coefficients. Put $M=-\min\beta_j$, $\delta=\max\beta_j-\min\beta_j$, and let $[a,b]$ bound the products on this type of triangle. For $S'$ the same expression $r_i f/D$ holds with
$$
f=\beta_i-B\frac{t_j+t_k}{1+t_i}-\frac{V}{1-t_i},\quad
B=\frac{\beta_j+\beta_k}{2},\qquad V=\frac{(\beta_j-\beta_k)(t_k-t_j)}{2}.
$$
Write $G=\delta(b-a)/(1-b)$ and $e=\max(\delta,(\delta+G)/2)$. The absolute value of $\beta_i-B-V/(1-t_i)$ is bounded by $e$. Indeed the coefficients on $\beta_j,\beta_k$ after extracting a minus sign are $(1\pm(t_k-t_j)/(1-t_i))/2$, and the extrema occur at endpoints. Thus
$$
-f\le e+M(1-2a/(1+b)),\qquad f\le e+M(2b/(1+a)-1),\qquad -r_if'\le G.
$$
For the last inequality, $r_if'=-B(t_j+t_k)r_i^2/(1+t_i)^2+2V/(1-t_i)$.

If $t_i\ge t_jt_k$, then $r_i^2(t_i-t_jt_k)\le(1-a^2)^2/2$ by completing the square. Otherwise, $1+t_i-t_j-t_k\le(1-t_j)(1-t_k)$ improves the bound on $-f$. A common upper bound on $r_i^2(t_i-t_jt_k)f$ is
$$
W=\max\left(\frac{(1-a^2)^2}{2}\,[e+M(2b/(1+a)-1)],
\ 2(1-a)(b^2-a)[e+M(1-a)^2/(1+a)]\right).
$$
Hence $(-S)''\le[e+M(1-2a/(1+b))+G+W/d^2]/d$, as used in "angular".

## Remaining terms and rounding

For any radial term $1/r-H(r)$ the test proves an upper derivative ceiling $J$ from $r^3(J+H'')-2>0$. Use $J=50$ in the star calculation and $J=18$ in the count calculation. A count hinge $\max(.70-r,0)^2$ is continuously differentiable, with pure second derivative at most 2 on both pieces. Each spoke occurs in two such terms. Add the absolute second derivative of the long-edge polynomial transfer where applicable.

For the opposite charge in the count test, $G(r)=1-((z-r)/(z-v))^5$ is between zero and one with $0\le G'\le5/(z-v)$ and $-20/(z-v)^2\le G''\le0$. The bracket $\tau+r^2-2(x^2+y^2)$ is at least $\tau+v^2-4z^2$. The upper second derivative in $r$ after multiplication by the nonnegative price $k$ is therefore bounded by
$$
k\,[20(4z^2-\tau-v^2)/(z-v)^2+20z/(z-v)+2].
$$
In $x,y$ the corresponding derivatives are nonpositive.

If $F''\le J$ in one coordinate on an interval of width $w$, subtract $Jr^2/2$ to obtain a concave function. Interpolating $F$ at the endpoints loses at most $Jw^2/8$. Apply this in each coordinate, with the three widths computed from the short and long grid spans. The local inequality in the count test is a minimum over all choices of one label per corner. A common ceiling works for every fixed choice separately, so the minimum over choices at the corners still gives a valid lower bound after subtracting the interpolation error.

The precision is 88 bits for Arb. The corner angle is floored from the lower endpoint at scale $10^{13}$. Its coefficient on the left is nonnegative. Residuals are floored as rationals. A positive two-spoke hinge uses both floors plus two units to give an upper bound on the right, and a negative one uses the negated sum of floors. In the opposite charge the multiplier of a negative sum of squares is rounded up. Sums involving signed multiples of $\pi$ are floored from Arb lower endpoints or, in the star test, use the rational upper bound $2\pi<6.2831854$. All integer operations in the box checks have arbitrary precision. Symmetry skips only boxes related by exchanging identical roles and side types.
