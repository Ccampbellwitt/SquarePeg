# C4 · A genuine triangle at a fixed fraction of the first-hit radius

**Paper theorem under local axis inequalities.** This upgrades
[the strict samples](2026-12-16-c4-first-hit-length.md) to genuine
contacts on the same Jordan curve. Only the steps specified below
have been checked in Lean. The two triangles may have different
diagonals. [The strict passage proof](2026-12-16-c4-long-crossing.md)
also gives connected sets of contacts at every slightly smaller
threshold. C4 and ROOT remain open.

## 1. Statement

Let E and F be the incoming and outgoing germs of an oriented planar
Jordan curve Γ at the origin, both parameterized away from zero. Write
ρ for signed distance, positive on the left, possibly the exterior.
Use

    α=(1+i)/2,   β=(1−i)/2,
    A(u,v)=αE(u)+βF(v),      H(u,v)=ρ(A(u,v)),
    G(u,v)=ρ(βE(u)+αF(v)),   Δ(u,v)=E(u)−F(v).

Suppose G≤0≤H on the two incident axes (at least one parameter
zero). No assumptions are made on the signs at straddling chords,
the radial variation, rectifiability or square exclusion.

For every sufficiently small r>0 take the first hits U,V of r on
E,F. Set

    s=r/√2,      h=(r−s)/(3+√2),      B=[0,U] × [0,V].

Somewhere in B there is H=0 with |Δ|≥h. There is also G=0
with |Δ|≥h, possibly elsewhere. Each is a right isosceles
triangle with all three vertices on Γ and leg ≥h/√2. The bound
applies to the actual distance between the acute vertices,
even if the arms return close to one another. An endpoint may
be the origin.

We prove the H statement. Reflection without reversing the
parameter exchanges the two predictions and the two domains,
giving the G statement. Assume to the contrary that

    H(u,v)=0 in B  implies  |Δ(u,v)|<h.                         (1)

Write U′,V′ for the first hits of s, Q=E(U′), P=F(V′).
Take r sufficiently small to work in one oriented Jordan chart
with Γ horizontal and the left domain above. Write Z⁺ and Z⁻
for small equal positive and negative vertical shifts of Z in
the chart, pulled back to the physical plane. All the necessary
shifts converge uniformly to the identity on the compact sets
used here. We use finitely many strict margins at each fixed r.

## 2. Move the cut past the joint corner

The original mixed rectangles are [0,U] × [0,V′] and
[0,U′] × [0,V]. We cannot simply cut both at (U′,V′). A
negative interval may run across that corner with a long chord,
leaving neither of the two pieces with both endpoints short.

We have H(U,v)>0 throughout 0≤v≤V′, by (1), the axis sign
and |Δ|≥r−s. Choose the first b in [U′,U] with H(b,V′)≥0.
Then b<U, and

    |E(b)|>s−h,       |E(u)|≤s+h for 0≤u≤b,
    H(u,V)>0 for 0≤u≤b.

Indeed if b>U′ then H(b,V′)=0 and on [U′,b] the residual on
the row is nonpositive. For every such u the vertical interval
from 0 to V′ gives a zero by the other axis sign. Thus E(u)
is within h of the initial F arc through P. The final inequality
follows on the outer edge by r−s−h>h. This includes b=U′.
[MovingCut](../SquarePeg/MovingCut.lean) proves the assertion.

We will use the three strips below. Omit the last if b=U′.

| Strip | Target at the end of the motion |
| --- | --- |
| [b,U] × [0,V′] | αF(v) |
| [0,b] × [V′,V] | βE(u) |
| [U′,b] × [0,V] | βE(u) |

Every corner has H≥0. Each edge where H can be negative
has **one fixed endpoint** Y among P, Q and E(b), with
m=|Y|>s−h. The arm from zero to that fixed endpoint has
norm at most R=s+h. Consequently

    √2 m > R+2h,      R/√2 < m−h,      m−√2 h > R/√2.         (2)

The strictness follows from m>s−h and (3+√2)h=r−s.
This is the reason for using the slightly enlarged prefix
bound R also on the vertical edge at b.

## 3. Winding of each excursion

First fix a horizontal edge, with Y=F(v) fixed and X=E(u)
variable. For a component of H<0 on the edge, both endpoints
have H=0, including the case when one is a corner. Close that
part of X by the straight segment back between its endpoints.
Denote the loop by K. The segment lies inside the open h-ball
about Y by (1). Write F₀ for the initial F arc through Y.

Here are the three zero windings we need.

1. **At iY.** Every point of K is within h of F₀. On the
   excursion use (1) and the sign change from H(u,0)≥0,
   and on the segment use Y. The targets i(Y−F(w)) along F₀
   are disjoint from K. They stay at distance ≥√2 m−R>2h
   from Y, and equality E(u)=i(Y−F(w)) would give
   A(u,v)=βF(w) on the closed left, impossible on the open
   excursion. They join 0 and iY. Nonzero winding at either
   would give nonzero winding at all of them. Since K lies in
   the open disk of radius R+h about zero, this would imply
   |Y−F(w)|<R+h throughout F₀. Hence K would lie inside the
   open disk of radius R+2h about Y, excluding nonzero winding
   at iY by (2). This is the [two-disk argument](2026-12-16-c4-first-hit-length.md#11-the-indices-must-agree-in-the-short-contact-regime).
2. **At (1+i)Y.** Its norm exceeds R+2h while K has norm <R+h.
3. **At (αY)⁻.** Move this point along the pushed path (αF₀)⁻
   to 0⁻. The open right path misses the original arc and stays
   inside radius m−h by (2), hence misses the closing segment.
   The index at 0⁻ agrees with the one at 0 for small pushes.

[ExcursionTargets](../SquarePeg/ExcursionTargets.lean) derives
all three argument lifts and the push tolerance from these
pointwise data. For a vertical edge interchange and conjugate the
arms. This preserves A up to conjugation, and the left domain
corresponds to the left domain when the parameter is also reversed.
The three targets for the variable F arc with fixed Y=E(u) are
therefore −iY, (1−i)Y and (βY)⁻. Conjugate charts with a
horizontal reflection in chart coordinates respect the same pushes.

## 4. Straighten only the necessary intervals

On each edge replace X on finitely many entire negative components
by the straight segments of §3, with their original endpoints.
Select enough components to cover every H<0 point with |Δ|≥2h.
This is possible by compactness of {H≤0, |Δ|≥2h} since (1)
makes H strictly negative there. Selected components have
disjoint interiors. [EdgeStraightening](../SquarePeg/EdgeStraightening.lean)
verifies the finite selection and continuous replacement, even
for infinitely many radial returns.

Call the resulting endpoint maps on the rim Ē and F̃ and put
Ã=αĒ+βF̃. On the original H<0 part, the variable point is now
within 2h of Y, so

    |Ã| > m−√2 h > R/√2.

On the remaining part Ã=A is on the closed left. Thus on
the entire modified rim, Ã⁺−Z⁻ avoids zero whenever Z is in
the closed right domain with |Z|≤R/√2, for sufficiently small
shifts. There is no such assertion about original negative arcs
at intermediate target values.

At the **initial target zero**, winding on this modified rim
equals winding of A⁺−0⁻ on the original rim. On a horizontal
replacement the removed path and the reversed segment yield the
loop α(K−iY) before pushing. It avoids zero and has winding zero
by §3.1. The same is true after the small pushes by compactness.
For a vertical replacement use the conjugate statement. In
particular the original rim is also nonvanishing. We use this
at the mixed rectangles and at all three strips, with one common
sufficiently small displacement. Write D(u,v) for the winding of
A⁺−0⁻ around the counterclockwise boundary of [0,u] × [0,v]
when used below.

## 5. The mixed degrees differ

Use [the first-hit cap comparison](2026-12-16-c4-first-hit-length.md#2-two-first-hit-comparisons).
For the lifts e,f at U,V and e′,f′ at U′,V′, in degrees, put
z=e−f′, w=e′−f. There are integers k,l with

    |z−360k|≤45,     |w−360l|≤45,      k+l=1.

We spell out why the old cylinder calculation still applies.
On the mixed rectangle through (U,V′), only its top can have
negative excursions. On the modified rim use the target αF(t)
for 0≤t≤V′. It is on the closed right and within R/√2. The
difference of the pushed argument changes of the following two
paths equals 360 D(U,V′), since the first followed by the reverse
of the second projects once counterclockwise and the modified
cylinder avoids zero.

* Go from (U,0,0) up the right edge and left across the top,
  keeping t=v.
* At (U,0) first increase t to V′, then go left along the bottom
  and up the left edge.

For computing the actual changes in the limit of small pushes
we can restore the original top. Its target is constant αP
on this first path. The removed loop of differences is
α(K−(1+i)P), so §3.2 applies. Now E(U)≠(1+i)P, as equality
would give A(U,V′)=αP on the closed right, contradicting §2.
On the first path, after division by α the original difference
is E−(1+i)F. The two outer first-hit edges therefore give
absolute change <180° by [FirstHitAngle](../SquarePeg/FirstHitAngle.lean).
The second path uses E−F(t) up to the last segment, with
change f′+180−e, and adds 45° on that segment. The original
paths are zero-free, so the angle changes of the pushed paths
converge to these changes, with the zero corrections just proved.

Thus |225−z+360 D(U,V′)|<180, forcing D(U,V′)=k−1.
Interchanging and conjugating as before gives D(U′,V)=l−1.
The two orientation reversals preserve the sign of the degree.
The degrees sum to −1 and hence differ. The angular arithmetic
is in [MixedIndex](../SquarePeg/MixedIndex.lean).

## 6. The three strips give equality

Consider first [b,U] × [0,V′]. On its modified rim move the
target from zero to αF(v) using αF(λv), 0≤λ≤1. The pushes
keep the difference nonzero by §4. At λ=1 we can replace
αF(v) by αF̃(v) by linear interpolation before pushing the
target. The only changes are on modified vertical intervals,
where F̃ interpolates between values of F on the initial arc.
The interpolated target stays within R/√2, and here |Ã| is
strictly larger. The assertion at the interval endpoints follows
by agreement or the same short-segment bound.

The terminal unpushed map is

    Ã−αF̃ = i(βĒ−F̃).

This misses zero on the whole rim. On the original H<0 pieces
we just gave a uniform separation. On the remaining pieces
coincidence would give F=βE, hence A=αF on the closed right.
As H≥0 we would have H=0, with |Δ|=|F|=|E|/√2. On the
off-axis edges this is at least (s−h)/√2>h by the fixed radius
bound, contrary to (1). On the bottom F=0 and E≠0.

By compactness we can now use the uniformly close terminal map
i((βĒ)⁻−F̃). Its winding equals the winding on the **original**
rim of i((βE)⁻−F). Indeed on each vertical replacement the
winding difference is, up to sign, the index of the F loop
at (βY)⁻, zero by §3.3 in the vertical convention. On each
horizontal replacement the unpushed correction is at (1+i)Y,
zero by §3.2 and stable under the small shifts. The restored map
misses zero on the whole strip because (βE)⁻ is strictly right
and F lies on Γ. Its winding is zero.

The other two strips use βE(λu), whose norm is bounded by R/√2
on the extended prefix. Now Ē interpolates between points of
that prefix on modified horizontal intervals. The terminal
identity is Ã−βĒ=i(Ē−αF̃), with coincidence E=αF excluded by
the same sign and length check. On any axis edge here E or F
is zero and the other is nonzero. Use i(Ē−(αF̃)⁻) and restore
the original rim by §3.3 on horizontal replacements and §3.2
in the vertical convention on vertical replacements. This map
again misses zero on the entire original strip.

Cancelling the shared edges in order therefore gives

    D(U,V′) = D(b,V′) = D(b,V) = D(U′,V).

This contradicts §5 and proves the theorem.

## 7. Scope and review

The common corner was the obstruction to applying the excursion
argument on separate half edges. Moving one cut restores complete
excursions on every required strip. Independent reviews by connector,
degree, Euclid and scale checked the strip comparisons and radius
bounds. The proof uses only the two weak inequalities on the axes
of one Jordan germ. How to force matching on a full diagonal, or
a protected change of sign of the missing vertex on a connected
family on the same curve, remains open.
