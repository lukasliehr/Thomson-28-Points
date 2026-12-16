# The 77-contact theorem

Let $Y$ be a stationary configuration of 28 distinct unit vectors with unordered Coulomb energy at most the energy of the [certified tetrahedral equilibrium](../local/README.md) $X$. If at least 77 chords of $Y$ have length at most $.90$, then $Y$ is congruent to $X$ up to an orthogonal transformation and relabelling.

The [78-contact result](../frontier/README.md) deals with at least 78 contacts. Suppose there are exactly 77. All contacts are strictly exposed edges. Choose a triangulation $T$ of the actual hull. Exactly one diagonal is missing from the contact graph. By [the first one-diagonal reduction](../single/README.md), the high-degree checks and the [13 further exclusions](../near/README.md), it suffices to treat row 370 of the [full hull catalogue](../residual/hulls.xz) with edge $(0,6)$ missing. The [combined checker](../remaining.py) accounts for all relabellings. We show that this position has energy strictly above $U=310.491543$ under the geometric restrictions already proved for competitors.

## Which chords to cut

A useful geometric distinction in this graph comes from the two endpoints and the two vertices opposite an edge. In a triangulation with only degrees five and six, flipping an edge while retaining these degrees requires six at both endpoints and five at both opposite vertices. The old endpoints lose one incident edge each and the opposite vertices gain one each. This is a way to select variables for subdivision. No flipped triangle is used as a supporting face.

The marked edge has this type, as do twelve further edges. The twelve 0-based columns in the upper triangle of the 28 by 28 pair array, in split order, are

~~~
371 225 307 340 215 282 108 1 313 251 3 110
~~~

Each short edge belongs to $[.56,.815]$ or $[.815,.90]$, encoded by 0 or 1. The endpoint $.815$ is grid point 1536 of 2048. The [plan](plan.txt) starts with all eight three-bit prefixes. Every prefix is removed from the required set exactly once, either adding both children or recording a terminal test. The required set must be empty at the end. Closed intervals can overlap at boundaries. Every tested mark keeps its full $[.90,1.078]$ range.

## Continuous bounds

[base.py](base.py) regenerates the first family of coefficients from one numerical seed. The middle column of the plan tells [the search](search.cpp) how many optimization steps in a fixed sequence of grids to try. The only use of this calculation is to propose coefficients. Each closed leaf uses the [same rounded price test](../matching/isolated_check.py) as the preceding exclusions, with the exact common-contact counts after removing $(0,6)$. The [replay](base.txt) verifies 466 leaves with a least surplus over $U$ of at least $1772\cdot10^{-9}$. This leaves 26 explicitly identified twelve-bit boxes.

[last.py](last.py) accepts just these 26 boxes. The first integer of an archive key is the binary word read with its first bit most significant. Each further nonzero integer $s$ bisects a previously high interval at $.8575$, grid point 1792, on column $|s|-1$. A negative sign takes $[.815,.8575]$ and a positive sign takes $[.8575,.90]$. The binary coverage check is repeated within each twelve-bit box. The fixed coefficients use the usual integer scales, with 306 nonedge subintervals, and the same tolerance of one millionth for each face. The [36 checks](last.txt) have least surplus $64959\cdot 10^{-9}$.

For an interval strictly inside a grid, [kernel.py](../matching/kernel.py) checks $0<l<h<2048$ and stores the integer $4096l+h$. This is distinguishable from either signed single cut. The [integer kernel](../matching/fast.cpp) recovers both endpoints exactly. It discards a subdivision interval $[x,x+n]$ only if $x+n\le l$ or $x\ge h$. The intervals retained on the requested side include the boundary. All upper curvature bounds and corner interpolation losses are those of the [matching proof](../matching/README.md). Enlarging a partially intersecting subbox for a lower estimate is safe.

The two routines cover every assignment and give positive lower bounds throughout. This contradicts $E(Y)\le E(X)<U$. By compactness, repulsion at collisions and stationarity of a minimizer, the only missing part of the global proof concerns fewer contacts.

After the prerequisite calculations, the two commands are

~~~sh
python -B narrow/base.py 14
python -B narrow/last.py 5
~~~
