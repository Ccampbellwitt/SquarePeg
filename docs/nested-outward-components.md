# Universal outward marker components need not be bridges

**Exact rational local obstruction.** Even a nonzero-degree,
connected ordered double-marker component spanning the entire
outward half-circle can select an exterior gap between its
endpoints in every direction. This is not a global square-free
polygon or an original two-ended cap example.

Use outward-normal coordinates $(x+y-2,y-x)$ on the normalized
E square prediction (a direct similarity, scale $\sqrt2$).
Then the E base and prediction are

$$
A=(-2,0),\qquad B=(-1,-1),\qquad C=(-1,1),\qquad Q=(0,0).
$$

The outward half-plane is the right half-plane. Use the
polygon in the following positive traversal order (all
coordinates are exact):

$$
\begin{array}{rrrr}
 B,&A,&(-3,-4),&(0,-4),\\
 (4,-4),&(4,4),&(0,4),&(-1/2,4),\\
 (-1/2,8),&(0,8),&(8,8),&(8,-8),\\
 (0,-8),&(-1/2,-8),&(-1/2,-12),&(0,-12),\\
 (12,-12),&(12,12),&(0,12),&(-4,12),\\
 (-4,1),&C,&(2,0).
\end{array}
$$

Close to B. The short C-to-B arc consists of the two
slant segments through (2,0). The long B-to-C arc includes
three nested right-half-square crosscuts of radii 4, 8, 12.
All connections between those crosscuts lie in the strict
left half-plane except at the joining endpoints. This is
a simple positive Jordan polygon: the outward crosscuts
are disjoint by their radii; the inward connections have
disjoint height ranges except at adjacent ends, or lie
strictly to their left. In particular the finite exact
edge intersection test verifies simplicity and orientation.

Short C-to-(2,0)-to-B closed by BC forms the clockwise
triangle containing Q and excluding A. B-to-A is a single
edge, with cancelling return chord. The exact winding
profile is

$$n=(0,1,0),\qquad q=(-1,1,0),\qquad w(Q)=0.$$

These are actual selected reverse exterior labels; the
companion test checks them by rational winding counts.

## 1. Every outward ray

Parameterize any outward nonzero direction by $d=(u,v)$ with
$u\ge0$. The ray is $t\mapsto td$; normalization to unit
direction is unnecessary. Beyond Q it meets the short arc
exactly once, at

$$t_Y=\frac{2}{u+3|v|},$$

since the two short slant edges have equations $x+3y=2$ and
$x-3y=2$. The entire outward part of each slant has
$|y|\le2/3$, and the displayed point belongs to precisely
the appropriate edge (or their shared vertex for v=0).

It meets each of the three long crosscuts exactly once,

$$
t_j=\frac{R_j}{\max(u,|v|)},\qquad
(R_1,R_2,R_3)=(4,8,12),
$$

because that crosscut comprises the three right-half-plane
edges of $\max(x,|y|)=R_j$. The formula includes both
tangent rays (u=0) and all corner directions ($u=|v|$).
No other long segment meets a positive outward ray:
all connections are strictly left except their crosscut
endpoints already counted. The beginning and ending
segments of the long arc are left as well.

Since $u+3|v|\ge\max(u,|v|)>0$, the unique short hit
occurs strictly before all three long hits. The short hit
crosses from exterior to interior along the ray; the
long crosscuts are traversed alternately outward counterclockwise,
clockwise, counterclockwise. Equivalently the signed H
intersections in positive boundary parameter order are
-1 on the short ray hit and +1,-1,+1 on the three long
ray hits, with the same signs at vertices by the half-open
count. The outward intervals have total winding

$$0,\ 1,\ 0,\ 1,\ 0$$

in order from Q to infinity. This follows from the
exterior initial value and the stated signed crossing
changes. All hits are isolated; vertex visits do not
change the crossing count because the incident values
of the transverse ray scalar have opposite signs.

The complementary long winding at Y is 1: it is disjoint
from the long loop, and near it on the initial exterior
side $W_s=-1,w=0$. All three long hits have $W_s=0$,
being outside the closed short triangle. Thus Y is a
genuine wide short marker and all three $Z_j=t_jd$ are
genuine selected narrow long markers.

## 2. Universal degree without a bridge

Take the whole closed outward direction interval on the
unit circle. Each ordered pair graph $d\mapsto(Y(d),Z_j(d))$
is compact connected, continuous by the displayed formulas,
and projects onto **every** direction. The graphs are
separated: the long hit radii differ by a fixed positive
amount uniformly in unit direction. They are therefore
distinct components of the actual selected ordered
double-marker fiber space over this direction interval.
Their local signed fiber masses are -1,+1,-1 respectively,
the products of the short -1 and long +1,-1,+1.

In particular the outer graph (j=3) is a **nonzero-degree
universal ordered component**, with a narrow boundary subarc
spanning the entire half-plane farther from Q than the
wide subarc. Nevertheless, not one of its pairs is a
closed-domain bridge. For every direction, the interval
$(t_1d,t_2d)$ is strictly exterior and lies strictly
between $Y$ and $Z_3$. Only the first narrow graph
$j=1$ consists of actual open-interior bridges. The
middle graph also crosses that exterior interval.

This obstruction persists despite the nesting of the
spanning boundary arcs and the fact that the chosen
outer ordered pairs have nonzero degree for every
direction. Ordered endpoint mass is not mass of actual
interior crosscuts. In a variant family of polygons one
can scale the base and first two half-crosscuts well below
the fixed outer radius, retaining the same ray formulas
and winding pattern with adjusted left-half-plane
connections. Such a family is not a shrinking sequence
on one fixed Jordan curve; no global square exclusion
is asserted.

The rational regression tests simplicity, labels, exact
ray-cut formulas, every hit winding and signed count, and
the gap winding sequence on both tangent endpoints, the
axis, both corner directions and open-sector representatives.
The analytic formulas above give the full continuum of
directions, not a finite sampling inference.
Independent exact BigInt rational checks passed all nine
representative directions; the companion Python
transcription remains unrun after executor disconnection.

This rules out using a universal ordered selected component
as a universal bridge component. A proof exploiting the
original global cap or actual color-level connectivity
will need an additional geometric input. The unrestricted
conjecture is open.

[Exact rational regression](../tests/test_nested_outward_components.py) submitted source; the independent BigInt checks ran as described above.
