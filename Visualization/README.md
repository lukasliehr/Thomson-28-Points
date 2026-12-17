# The three orbits

![The three orbits and the edges of the convex hull](thomson-28-minimizer.svg)

Gold marks the tetrahedron. Teal and blue mark the orbits of the normalized
vectors $(a,b,1)$ and $(c,1,d)$, respectively. A turn of $120^\circ$ about
$(1,1,1)$ acts by a cyclic coordinate permutation and closes the animation.

From the repository root run `python3 -B Visualization/make_svg.py`. The
program uses the Python standard library. It reads the [coordinate table](../Certificates/Reference/local/candidate.txt),
finds the supporting triangles, verifies edge incidences and checks the
permutation at the two ends of the loop. Its floating-point calculations
serve only to draw the picture. The [integer interval calculation](../Certificates/Independent/candidate.py)
separately certifies the geometry.
