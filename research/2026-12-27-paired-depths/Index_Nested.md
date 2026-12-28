# An alternative to the depth ratio in test C

This paper appendix uses the notation, section numbers and test C of the enclosed earlier note SquarePeg_Signed_Area.md. The proof below is separate from the gradient theorem and from the Lean audit.


Keep the thin cone and the single graph on each recurring band in test C, including (2). Impose no bound on backtracking of the opposite arm. Instead require, on arbitrarily small such bands, a positive integer $N$ with

$$
  2\delta(1.03)^{N-1}\le B/7,\qquad
  N\left(\frac{F^2}{3.12}-.81A^2\right)>.005\delta^2. \tag{10}
$$

Then the conclusion of the theorem still holds. In particular, this applies along a sequence with $B\to0$, $A/\delta\to0$, $\delta/B\to0$, and $F/\delta$ bounded below by a positive constant. In that case (2) holds eventually, and a sufficiently large fixed $N$ works for all sufficiently late bands.

Work under square exclusion at the tip supplied by section 2, with the extension of $f$ and the area-preserving homeomorphism $H$ of section 6. The assertion that every local lower mark of depth in $(4A,B/4)$ maps into $\Omega$ uses no backtracking bound. The same holds for the estimates on the inverse in the open exterior window of section 6. In particular, for an exterior point $(x,w)$ with $8A<x<B/7$ and $0<w<.06x$, the inverse $(t,v)$ misses $\Gamma$, and $x<t<1.1x$. For $w=.05x$ it satisfies $v>.01t$ and is exterior.

For $2\delta\le z\le 1.03B/7$ let $W_z$ consist of the points of
$$
  \{(x,w):8A<x<z,\ 0<w<.06x\}\setminus\overline\Omega
$$
that can be joined to the line $w=.05x$ by a path within this same open set. Each $W_z$ is open since a sufficiently small ball about any of its points lies in the open set and can be traversed by straight segments. The sets increase with z. Define the decreasing compact sets
$$
  C_z=\{(t,v):0\le t\le\delta,\ -f(t)\le v\le .01t\}\setminus W_z.
$$
They contain the entire strip between the extended graph and the axis, including its boundary. Only their parts of positive height can change. Thus the difference in area between any two of these sets is at most $\int_0^\delta .01t\,dt=.005\delta^2$.

For $2\delta\le z\le B/7$ we claim that
$$
   H\big(C_{1.03z}\cap\{t\ge9A\}\big)\subseteq C_z. \tag{11}
$$
Take such an input and write $(x,w)=H(t,v)$. The direct estimates of section 6 use only $v\ge-f(t)$ and $|v|\le .01t$. Thus $8A<.97t<x\le t\le\delta$, $w\ge-f(x)$ and $w\le.02x$. If $w>.01x$, the vertical segment to $.05x$ is exterior by the thin cone, so the point belongs to $W_z$. It suffices to exclude membership in $W_z$.

Lift a path witnessing that membership by $H^{-1}$. Its lift avoids $\Gamma$ and ends in the exterior with $v>.01t$. The entire lift is therefore exterior. Its depth is positive and uniformly small, so it cannot meet the axis, which lies in $\Omega$ there. Hence $v>0$ throughout. Stop the lift at the first point with $v=.011t$, or at the endpoint if there is no such point. The initial input has $v\le .01t$, so the retained part has $v\le.011t$ and its last point has $v>.01t$. Along this part, using the variables for each point of the lift and its image, we have
$$
  0<h=f(s)+v\le .01(t+.4h)+.011t,
  \qquad h\le\frac{.021}{.996}t.
$$
It follows that $8A<x<t<1.03x<1.03z$. The retained path is thus in the exterior window defining $W_{1.03z}$. Extend it vertically at its last depth to $v=.05t$, staying exterior by the cone. This puts the initial input in $W_{1.03z}$, a contradiction proving (11).

Consider the following open triangle in the output plane.
$$
  x=\delta-y,\qquad 0<y<F/1.56,\qquad -F+1.56y<w<0.
$$
It lies in every $C_z$ since $0<x<\delta$ and $f(x)\ge F-.4y$ by the Lipschitz bound. To reach the triangle one would need $h=t-x\le y$, whereas
$$
  1.16y < w+f(x)=(1+mn)h\le 1.16h
$$
by the side formula for $T$. The triangle has area $F^2/3.12$. Discarding depths below $9A$ costs at most $\int_0^{9A}.02t\,dt=.81A^2$. By area preservation, (11) yields
$$
  \operatorname{area}(C_z)-\operatorname{area}(C_{1.03z})
  \ge F^2/3.12-.81A^2.
$$
Sum over $z=2\delta(1.03)^j$ for $0\le j<N$. The left side telescopes to at most $.005\delta^2$, contradicting (10).
