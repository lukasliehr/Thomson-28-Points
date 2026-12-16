# A four-mark proof that chords through 0.903 are exposed

Use [the energy inequality (1)](README.md) with \(E\le U=310.491543\), stationarity and strict separation above 0.562. The conclusion is independent of the covering and common-neighbor tests. Run [check.py](check.py) and then [exposure.py](exposure.py).

The proof marks a putative short nonedge and two points that obstruct its supporting plane. All four marks move toward the same pole at the same speed. Taking the tangent directions to be **unit vectors** gives an identical one-variable test for the 96 mark-to-free-point incidences. The remaining six pair contributions are convex in the cosine of the azimuth gap. This reduces the five geometric parameters of the obstruction to one. The final certified surplus exceeds 0.0017.

## 1. Two obstructions

Take \(X,Y\) at chord \(d\le D=0.903\). Use orthonormal coordinates along their sum, difference and a common normal. Then
\[
 X=(h,R,0),\quad Y=(h,-R,0),\quad R=d/2,\quad h=\sqrt{1-R^2}.
\]
Write \(r=0.562^2\), \(T_0=1-r/2\), \(n=(1,0,0)\). For each remaining point \(Z=(A,b,w)\) put \(x=2h(A-h)\). The vector \((2h,0,\lambda)\) exposes the pair if
\[
 x+\lambda w<0
\]
for every remaining point. Assume there is no such \(\lambda\). Some \(x\ge0\), and separation from \(X,Y\) implies
\[
 0\le x\le 2R^2-r\le X_*:=D^2/2-r,
 \qquad |b|\le (2R^2-r-x)/(2R).
\]
In particular \(h^2\le T_0\) and \(0.892<h<0.919\). Every remaining point has \(A\le T_0/h<0.944\).

For \(x\ge0\) one has \(w^2=R^2-x-x^2/(4h^2)-b^2>0\). For example \(R^2\ge r/2>0.157\), \(X_*<0.092\), \(|b|<0.117\), and substitution suffices. Thus an obstruction with \(w=0\) is impossible. Comparing the strict upper and lower bounds on \(\lambda\) gives two distinct points \(Z,W\), with normal components of opposite signs, satisfying
\[
 x_Z/|w_Z|+x_W/|w_W|\ge0.
\]
Take \(x=x_Z\ge0\). Write \(a_Z,a_W\) for their first coordinates. If \(x_W=-y<0\), then squaring and cancelling the terms in \(x^2y^2\) gives
\[
 R^2(y^2-x^2)\le xy(x+y)+b_Z^2y^2-b_W^2x^2,
 \quad y\left(1-\frac{x+b_Z^2}{R^2}\right)\le x .
\]
Here division by \(x+y\) and \(y^2/(x+y)\le y\) give the second inequality. With \(q=1/R^2\),
\[
 (x+b_Z^2)/R^2\le xq+(1-(r+x)q/2)^2.
\]
This convex quadratic on \([4/D^2,2/(r+x)]\) is bounded by the maximum of its endpoint values
\[
 M(x)=\max\{2x/(r+x),\ 4x/D^2+[2(X_*-x)/D^2]^2\}.
\]
Both increase on \([0,X_*]\) since \(2X_*<D^2\), and \(M(X_*)<1\). Hence \(y\le Y(x)=x/(1-M(x))\), also increasing. With \(h_*=\sqrt{1-D^2/4}\), the bounds valid for either sign of \(x_W\) are
\[
 a_Z\ge h_*+x/(2h_*),\qquad a_W\ge h_*-Y(x)/(2h_*).
\]
Indeed \(h+x/(2h)\) increases in \(h\) here. The code checks \(a_W>0.798\) even at the last right endpoint.

## 2. A common shift and velocity

For each mark \(X_i\) of height \(a_i=n\cdot X_i\), use
\[
 e_i=(n-a_iX_i)/\sqrt{1-a_i^2},\qquad V_i=c e_i .
\]
At degree \(\ell\) let \(A_{i0}=Y_\ell(X_i)\), \(A_{i1}=\partial_{e_i}Y_\ell(X_i)\), and
\[
 A_{i2}=\big(\partial_{e_i}^2-\partial_{X_i\times e_i}^2\big)Y_\ell(X_i).
\]
Use the homogeneous polynomial realization, or equivalently the real derivatives along the null line of [the pair calculation](README.md). Their squared norms are \(N_{\ell k}=(\ell+k)!/((1+\mathbf1_{k>0})(\ell-k)!)\) with zero cross terms at one mark. Coefficients \(b_{\ell k},c,m\) are [jets.json](jets.json) divided by \(10^{14}\). Take \(Q_{i\ell}=\sum_{k=0}^2 b_{\ell k} A_{ik}\) omitting inadmissible orders and zero weights.

For a free point \(y\), set \(t=X_i\cdot y\), \(T=1-t^2\), \(u=e_i\cdot y\), \(s=|X_i-y|\), so \(|u|\le\sqrt T\). The incidence test is
\[
 \frac1s+\frac{cu}{s^3}+\sum_\ell\left[
 b_{\ell0}P_\ell(t)+b_{\ell1}uP'_\ell(t)+b_{\ell2}(2u^2-T)P''_\ell(t)\right]>m.
\]
After clearing \(s^3\), the difference is a quadratic \(A+Bu+Du^2\) with coefficients polynomial in \(s\). Positivity at both endpoints follows from \(F=A+DT>0\) and \(F^2-B^2T>0\). Require in addition at least one of \(D\le0\), \(4AD>B^2\), \(B^2>4D^2T\), covering every possible interior minimum. The univariate Bernstein proof on \([0.562,2]\) uses 81 leaves.

## 3. The six remaining pairs

For a pair of marks use
\[
 t=X_i\cdot X_j,\quad u=e_i\cdot X_j,\quad v=X_i\cdot e_j,\quad s=e_i\cdot e_j,
 \qquad f(t)=(2-2t)^{-1/2}.
\]
Put \(C_{kl}=\sum_{\ell>0:p_\ell>0}b_{\ell k}b_{\ell l}P_\ell/p_\ell\). A prime means differentiation in \(t\). Let \(K\) be the total cross contribution \(\sum Q_{i\ell}\cdot Q_{j\ell}/p_\ell\), and \(T=1-t^2\). It equals the sum of the following rows.

| Orders at the two marks | Contribution to \(K\) |
|---|---|
| 00 | \(C_{00}\) |
| 01 and 10 | \((u+v)C_{01}'\) |
| 02 and 20 | \(2(u^2+v^2-T)C_{02}''\) |
| 11 | \(uvC_{11}''+sC_{11}'\) |
| 12 and 21 | \((u+v)[(2uv-T)C_{12}'''+(4s+2t)C_{12}'']\) |
| 22 | \((2u^2-T)(2v^2-T)C_{22}^{(4)}+[8t(u^2+v^2)-4tT+16uvs]C_{22}'''+[4(u^2+v^2)-2T+8s^2-4]C_{22}''\) |

These formulas result by differentiating the addition kernel at the two marks separately, holding the chosen directions fixed. In particular order two at \(i\) contracts the ambient Hessian against \(2 e_ie_i^T-I+X_iX_i^T\). On a function \(g(t,v)\) this gives
\[
 (2u^2-T)g_{tt}+2(2us+tv)g_{tv}+(2s^2-1+v^2)g_{vv}.
\]
Taking \(g=(2v^2-T)C_{22}''\) gives the final row.

Set \(W=f+c(u+v)f'-K\). The code stores this in the ten terms
\[
 (1,u+v,u^2+v^2,uv,s,(u+v)uv,(u+v)s,(uv)^2,uvs,s^2).
\]
The right side of the energy inequality is strictly above
\[
 B_0+\sum_{i<j\text{ marked}}W_{ij},\qquad
 B_0=12(24p_0-\sum p_\ell)-U+96m
 -2\sum_{\ell,k} b_{\ell k}^2N_{\ell k}/p_\ell .
\]
The last sum uses only positive degrees and weights. Its factor two is half the number of marks.

## 4. Convexity reduces the geometry to one interval

Write \(W(a,b,k)\) when the two heights are \(a=\cos\theta_i,b=\cos\theta_j\) and the cosine of their azimuth gap is \(k\). Then with \(R=\sqrt{1-a^2}\) and \(S=\sqrt{1-b^2}\) the arguments are
\[
 t=ab+kRS,\quad u=Rb-kaS,\quad v=Sa-kbR,\quad s=RS+kab.
\]
The checker proves three properties.

1. For \(a\in[0.892,0.944]\), \(b\in[0.798,0.944]\), the function is convex in \(k\) whenever \(t\le0.843\).
2. At \(k=-1\) on this same rectangle the derivative in \(k\) and both derivatives in the heights are positive.
3. At \(k=0\) both height derivatives are positive on the same rectangle with \(a\le0.919\) and \(ab\le0.843\).

For the first test use
\[
 \alpha=ab-RS,\quad \beta=ab+RS,\quad z=(1+k)/2 .
\]
The extreme values are bounded by \(0.438\le\alpha\le0.79\), \(0.95\le\beta\le1\). The minimum of \(\beta\) comes from the largest colatitude difference, at heights 0.944 and 0.798. The code checks the endpoint comparisons rationally. On this enlarged box, \(t=\alpha+z(\beta-\alpha)\), \(s=z(\alpha+\beta)-\alpha\), and
\[
 u+v=2(1-z)\sqrt{1-\alpha^2},\quad
 uv=(1-z)^2(1-\alpha^2)-z^2(1-\beta^2).
\]
Thus \(u^2+v^2\) is twice the sum of these last two squared terms. In `angular`, write \(W=g(t)\cdot T(z)\) in the ten displayed terms. Test
\[
 g\cdot T''+2(\beta-\alpha)g'\cdot T'+(\beta-\alpha)^2g''\cdot T>0 .
\]
For the height derivatives, moving the first mark with unit speed along \(e_i\) increases its height at rate \(R>0\) and changes \((t,u,v,s)\) at rates \((u,-t,s,-v)\). Interchange marks for the other derivative. The \(k\) rates are \((RS,-aS,-bR,ab)\).

The code covers these boxes by exact rational bisection and Arb ball evaluations with 96-bit precision. It discards a box outside the required product range only upon a strict lower enclosure above 0.843. For stable evaluation, the ten polynomial parts are recentered at a nearby multiple of \(1/32\) before conversion from rational coefficients to Arb balls. The choice of center can be arbitrary. The only other floating-point conversion reports an already verified surplus.

Now the two pairs from \(X,Y\) to \(Z\) have opposite azimuth cosines. Convexity bounds their sum below by \(2W(h,a_Z,0)\), and likewise for \(W\) as the second obstruction. The pair of obstructions contributes at least \(W(a_Z,a_W,-1)\) by properties 1 and 2. These uses of convexity stay below the product cutoff because \(t\) is affine in the cosine. For the height reductions at cosine zero, \(ha_Z,ha_W\le T_0\) by averaging the products with \(X,Y\), and lowering positive heights preserves this condition.

Finally split \([0,X_*]\) into 512 equal intervals. For each \([x_0,x_1]\) use
\[
 H=h_*+x_0/(2h_*),\qquad A=h_*-Y(x_1)/(2h_*).
\]
By properties 2 and 3 the total lower bound becomes
\[
 B_0+W(h_*,h_*,-1)+2W(h_*,H,0)+2W(h_*,A,0)+W(H,A,-1)>0.0017 .
\]
This contradicts \(E\le U\), including in the case of equality of two blocking-plane thresholds. Hence there exists a strictly exposing normal. The numerical search [optimize4.py](search/optimize4.py) chose its coefficients at a square. The convexity and interval proof handles the full obstruction family.
