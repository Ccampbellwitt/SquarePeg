# Half-plane marker incidence and the midpoint obstruction

**Elementary conditional geometry at positive size.**
This does not force a common pair on the original connected
families. Assume square exclusion whenever using opposite
prediction signs or excluding complementary contact.

## 1. A common marker-acute pair at equal side

Normalize the interior triangle I by a direct similarity to
$A_I=0,B_I=1,C_I=i,Q_I=1+i$, with side one. Its actual
segment mark is $X=\lambda(1+i)$, $0<\lambda<1$.
Let E have the same physical side and oriented leg
$D_E=e^{i\theta}$, and let its wide marker Y lie on any
outward-half-circle ray, so relative to its normalized
coordinates $Y-Q_E$ has nonnegative dot product with
$Q_E-A_E$.

Suppose $X=Y$ and a physical acute vertex is shared, with
either acute label on either triangle. Write
$a=1-\lambda,\ b=\lambda$, both positive, $a+b=1$.

If the shared I acute vertex is B, let
$w=X-B_I=-a+ib$. If it is C, let
$w=X-C_I=b-ia$. In E-oriented coordinates write
$z=e^{-i\theta}w=u+iv$. Since the common vertex is an acute
E vertex, its normalized displacement to Q is either i or
1. In both cases the outward half-plane condition gives

$$
u+v\ge1,\qquad
u^2+v^2=a^2+b^2<1.
$$

In particular u,v>0: if u≤0 then v≥1, contradicting the
squared norm, and conversely. Also

$$
(u-v)^2=2(a^2+b^2)-(u+v)^2\le(b-a)^2.
$$

If the shared I vertex is B, the leg dot product divided by
the positive $|w|^2$ normalization has the sign of

$$
\Re(w\overline z)=-au+bv,\qquad
2(-au+bv)=(b-a)(u+v)-(u-v).
$$

If the shared I vertex is C, use instead

$$
\Re(w\overline z)=bu-av,\qquad
2(bu-av)=(b-a)(u+v)+(u-v).
$$

The bound $|u-v|\le |b-a|$ and $u+v\ge1$ imply in either
case a nonnegative dot for b≥a, nonpositive for b≤a.

Equality for the B case forces $u=b,v=a$: for b≠a this
follows by equality in the two bounds; for b=a, $u=v$ and
the common norm plus $u+v\ge1$ give $u=v=a=b=1/2$.
Thus $w/z=i$, or $D_E=iD_I$. For the C case equality
similarly forces $u=a,v=b$ and $D_E=-iD_I$.

At these equality orientations reconstruct the E prediction:
if E's shared acute label agrees with I's, $Q_E=A_I$ is
a genuine fourth square vertex (all I and E sizes positive).
If E's shared acute label is the other one, $Q_E=Q_I$,
contradicting the strict opposite prediction signs. Thus
under square exclusion the leg dot cannot vanish at an
actual same-side common marker/acute incidence, for any
of the four label choices. Its sign must be that of
$\lambda-1/2$.

**Midpoint consequence.** At $\lambda=1/2$ an equal-size
common marker/acute pair is impossible. A connected actual
common-pair equal-side continuum traversing the two
lambda-half intervals would force a square or contradict
the strict signs at a positive-size intermediate point.
No actual common-pair continuum is obtained here.

Tangential endpoint refinement: when the shared E acute
vertex is B, $u+v=1$ makes the ray displacement
$(z-i)=u(1-i)$ with u>0; when shared E acute is C it is
$(z-1)=v(-1+i)$ with v>0. Only the tangent *toward* the
shared acute vertex can participate in an equal-side
common pair. The opposite tangent cannot.

Without assuming equal side, the same physical common pair
has length
$|X-T|=s_I\sqrt{\lambda^2+(1-\lambda)^2}$.
The E outward half-plane projection along its diagonal
normal has length at least $s_E/\sqrt2$ from its acute
vertex. Hence

$$
\frac{s_E}{s_I}\le
\sqrt{2(\lambda^2+(1-\lambda)^2)}.
$$

In particular an actual midpoint common pair forces strictly
$s_E<s_I$ under square exclusion. More generally on compact
positive-size bands of a fixed square-free curve there is
uniform separation from the forbidden midpoint/equal-size
incidence: a sequence of approximate shared marks and acute
vertices, side differences tending to zero, and lambda
tending to 1/2 would have a genuine positive-size limit.
Prediction signs persist because the limiting Q's cannot
lie on the curve; the closed outward condition persists.
The limit would be precisely the forbidden incidence proved
above. This is useful clearance, not a forced intersection.

## 2. Explicit obstruction to automatically matching the markers

The existing exact polygon and connected positive band in
[same-observer-180](same-observer-180.md) have identical B
and equal sides, with both required refined labels and an
actual I segment marker. At unit scale their data are

$$
B=0,\quad A_E=(12,5)/13,\quad Q_E=(5,-12)/13,\quad
X=(577,-389)/980.
$$

Direct rational arithmetic gives

$$
X-Q_E=(2601,6703)/12740,\quad
Q_E-A_E=(-7,-17)/13,\quad
(X-Q_E)\cdot(Q_E-A_E)=-66079/82810<0.
$$

Thus X is strictly behind the **entire outward half-plane**
of E. By continuity the same is true on a smaller connected
positive band of the polygon with its actual selected I
marker. The model-free half-circle theorem supplies E wide
and narrow markers and interior level continuations on
every outward direction, yet none of these outward-ray
markers can equal this I mark. This obstruction is
stronger than failure of a single diagonal-ray comparison.
The polygon is not claimed globally square-free or an
original two-ended cap counterexample.

In particular a common B with equal side, even held over
a connected interval, does not guarantee matching of
wide marker and segment marker. One must use the global
continuations to force X into the outward sector and onto
the relevant E short hit class, or obtain another actual
common pair by topological separation.

## 3. Connected spanning arcs from the ordered double fiber

Fix a positive E base of the specified reverse exterior
class. Include the entire closed outward direction interval
as a parameter. On this interval the selected ordered
double marker zeros (Y,Z) form a compact space: the ray
coefficients are bounded at positive size; Q and arc ends
are clear; the complementary winding labels are locally
constant on the joint zero set; and strict coefficient
order cannot approach equality because the two marked arcs
are disjoint except at the two base ends, off all the rays.
The oriented fiber degree is -1 for each direction by the
ray ladder and ordered product proof.

The compact clopen-component argument gives a component
projecting onto **every** direction. If each component
missed some direction fiber, it would have a clopen
neighborhood missing that compact fiber; a finite clopen
partition would have zero locally constant degree on the
connected direction interval, contradicting total -1.
This argument applies to the two-scalar-row fiber just as
to the one-row level witness. It does not presume a
continuous choice of one pair for each direction.

The coordinate images of this component are connected
compact subsets of the embedded short and long boundary
arcs. Thus each image is an actual boundary subarc,
wholly in the outward closed half-plane and spanning both
tangent rays. The component itself retains the pointwise
ordered genuine pairs. The two subarcs are disjoint by
opposite arc order. Clipping between extreme angular hits
gives disjoint half-plane crosscuts with strict interiors
in that half-plane: use first hit of the final tangent
and last hit of the initial tangent before it, so no
intermediate point lies on either tangent. Their tangent
line endpoint intervals nest (otherwise planar alternation
forces intersection). This is an order constraint within
one base, not positive-size matching to I.

The wide spanning subarc collapses uniformly on any
shrinking base sequence. If a narrow spanning subarc
sequence contains both collapsing and remote points, take
a Hausdorff subsequence and a limiting diagonal orientation.
Its limit is a connected subset of the fixed Jordan
boundary in the limiting closed outward half-plane
through the collapse point p, with p and a distinct point
both present. Such a subset contains a nontrivial one-sided
boundary subarc starting at p (use the circle
homeomorphism). Therefore that one-sided arm cannot have
all 360 degrees of limiting directions. This rules out
mixed collapse/escape on a known full-direction arm
(or if both arms are full-direction). It does not rule
out a narrow spanning arc approaching p through the other
arm, collapsing entirely, or escaping entirely. The
ordered degree-selected pairs also need not themselves
be open-interior bridge pairs.

One can alternatively obtain spanning wide or narrow
subarcs by fixing an interior level $\theta$ of the
continuous color separator, applying the same component
argument over the direction interval, and taking
Hausdorff limits as $\theta\downarrow0$ or
$\theta\uparrow1$. The ordered double fiber above is
stronger because it retains actual paired endpoints.

## 4. Visibility of escaping strict bridges

Assume at a boundary point p a specified one-sided arm has
every limiting direction. By the two-ray lemma, escaping
strict bridges can have at most one limiting direction d.
Let $\alpha$ be the continuous true argument lift
$\Theta_p$ on the nontrivial closed radial segment in K
from p in that direction. For a sequence of strict
bridges from $Y_n\ne p$, $Y_n\to p$, length at least
$\delta>0$, with directions $d_n\to d$, put
$R_n=Y_n+(\delta/2)d_n$. This is inside the bridge and
converges to $p+(\delta/2)d$, with true lift tending
to alpha. The straight interval from Y_n to R_n misses
p (its open part is strictly interior). Its argument
change has magnitude less than pi, since a line segment
avoiding its observer lies in an open half-plane based
at that observer. Thus every limiting lift of Y_n belongs
to $[\alpha-\pi,\alpha+\pi]$.

A sufficiently short full-direction arm is confined by
the existing radial cut to one consecutive closed
interval $[\alpha+2\pi k,\alpha+2\pi(k+1)]$. Its
intersection with the above interval has width at most
pi (only k=-1,0 can give a nonempty interval). Hence
limiting directions of these escaping-bridge starts on
the specified arm lie in at most a semicircle. The
argument does not assign a direction to Y_n=p.
Consequently a bridge-selected family whose Y projection
covers a full outgoing tail with uniformly remote bridge
companions would contradict full directional coverage.

The missing hypothesis is precisely that last sweep
with remote **actual bridges**: the bridge relation
need not admit a connected selection; ordered double
marks need not be bridges; interior levels may enter
same-color gaps; and connectedness of the full Y image
need not give a small-side, uniformly remote bridge
realization of each point of the tail. The earlier germ
and tangency-switch examples illustrate these
obstructions. This is a paper restriction, not a new
unrestricted proof.

The elementary scalar inequalities admit a separate
conditional Lean formalization. No new geometric Lean
instantiation, common-pair forcing, or original carrier
matching is asserted here.

See [the remote visibility and prefix-cut note](remote-bridge-visibility.md) and [the nested outward component obstruction](nested-outward-components.md).