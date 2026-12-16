# Four ordered returns at a moving intermediate depth

**Paper argument.** Use the
[simultaneous returns](2026-12-16-c4-equal-depth.md)
and their normalization. Coordinates are depth
x=−Re and signed ordinate y=Im after reflection to make the
rotation positive. The compact connected marked barrier K has
two specified members with p=0 and t of opposite signs. At a
member of K write

    P=(−p,t),  C=(c,t+p+b),  B=(b,t−p−c),  M=(m,t+b−c),
    m=c+p+b≤W,    p,b≥0,    c≥δ>0.

The genuine gap mark C=J(u) lies on an embedded opposite gap
arc J with endpoint depths W, interior depths in [δ,W).
Orient J from the endpoint of lower y to the endpoint of
higher y. Complementary arcs A−,A+ join Q=0 on the near
support to J(0),J(1) respectively, disjoint except at Q.
Only genuine contacts are used on these arcs.

## 1. Ordered pairs on the gap

Let T be a compact connected metric base. Suppose u,h are
continuous on T and

    x(J(u))<h<W.

Then there is a compact connected set of marked pairs covering T,
with Y−=J(v−), Y+=J(v+) such that

    0<v−<u<v+<1,    x(Y−)=x(Y+)=h,    y(Y−)<y(Y+).

Use coordinates (r,s) on the closed unit square to set
v−=ru and v+=u+s(1−u). The residuals are x(J(v−))−h,
x(J(v+))−h. The first has strict signs +,− on the left and
right and the second −,+ on the bottom and top. Thus the full
fiber has degree −1, by interpolation to (1/2−r,s−1/2).
The ordered part of the roots is clopen because equal ordinates
would violate injectivity. For each fixed base point increase h
to a number sufficiently close to W, still below W. The same
boundary and separation conditions hold throughout. All roots
at the new height are ordered since v− and v+ approach 0 and 1,
respectively, as h increases to W, by compactness on each side
of u and strict interior depth. The localized degree of the
ordered part at the original height is therefore −1 as well.
Here one uses homotopy invariance for an isolated compact part
of the total root set, equivalently the local constancy argument
below applied along the interval of heights. The deformation
proves a degree assertion only. Selection is made directly on
the original base, not by restricting a selected continuum.

For any clopen part of the ordered roots over T, its degree in
each fiber is locally constant. Indeed isolate the fiber part
by an open subset with compact closure in the open square and
disjoint from the remaining fiber roots. Choose its boundary
free of roots. Compactness of the two complementary closed
pieces of all roots keeps the same isolator valid nearby. The
residuals vary uniformly and the boundary norm has positive
minimum, giving degree invariance by straight interpolation.
This argument does not require local path connectedness of T.
A clopen piece missing a fiber has degree zero everywhere.
If no component covers T, each component has a clopen
neighborhood missing some fiber, by compact quasicomponent
separation. A finite subcover and disjointization would give
total degree zero. This proves the connected selection.

## 2. Completing the ordered layer

On that compact connected selection, apply height_match to
A+ with the target v+ and positive ordinate sign. The reference
mark is near J(0), since at depth W all A+ contacts are strictly
above J(0) by branch_order. This gives a compact connected
cover with X+ on A+ at depth h strictly above Y+. Apply
height_match once more to the new base for A−, target v− and
negative sign, using the reverse reference. The resulting
compact connected family covers T and carries

    y(X−)<y(Y−)<y(Y+)<y(X+)

at the single depth h. This does not assume the two branches
or the gap are graphs. Further layers may be appended on the
same family, one at a time. In particular the two
complementary returns at the original depth c can be carried
first, with their strict signs relative to C, whenever c<W.

## 3. Collinearity at a prescribed combination

Let K be as above. Use any continuous h on K with

    c<h<W whenever p>0.

For example h=c+k(p+b) for any fixed 0<k<1. One may require
PQ to pass through a specified continuous convex combination
Z of the four returns at depth h. The weights may depend on
all the marked data. In the same construction one may include
other ordered layers and returns at c and take the combination
over any of these layers, including C.

To avoid endpoint degeneracies put L=max over Γ of |y|.
Choose η>0 so small that p≤η on K implies

    δ|t|>pL,

by compactness and P≠Q. On that collar replace u continuously
by a clipped u' in (0,1) agreeing with u for p≥η. This is
possible since c=W implies p=0. For instance blend u with
1/2 using weight min(1,p/η) on u. Put c'=x(J(u')) and
replace h by c'+k'(W−c'), with k' continuous into (0,1)
equal to (h−c)/(W−c) on p≥η. Obtain k' by clamping that
quotient into a fixed compact subinterval of (0,1) containing
its values for p≥η, and blending to 1/2 for p≤η/2.
Do the same for any additional layers. Use C'=J(u') in the
auxiliary construction of all marks. The weight formulas
must be continuous on the clipped data as well, or extend
the prescribed weights from the closed part p≥η into the
simplex by continuous extension and retraction.

Apply §§1–2 over K. On the resulting connected cover, the
continuous scalar

    p y(Z)+t x(Z)

has opposite signs at the chosen tangent members since
x(Z)≥δ. It therefore vanishes somewhere. No zero can be
in p≤η by the strict bound. Thus the original data apply
at that member and Z is on the ray from P through Q,
strictly beyond Q. The same reasoning for the unmodified
two complementary marks at c gives a three-point layer
X−,C,X+ with PQ through any prescribed convex combination.
All marks in the intermediate layer are distinct from Q,C and, if h≠m, from M.
At most one can coincide with B. Of the simultaneous
complementary marks at c and the four intermediate marks,
at most one in total can be B. B itself may be Q unless
separately excluded. Choosing Z equal to the upper return
at c gives t<0 by [Barrier.five](../SquarePeg/EqualDepth.lean) and hence B≠Q.

There is no conclusion here that two separately specified
convex combinations are on the ray at the same member.

## 4. One connected transfer from the marked barrier to the opposite pocket

Return to the odd open component Ω of
[the proper map](2026-12-16-c4-exterior-joint.md#1-a-proper-two-dimensional-map). Here
B,M remain genuine, but both P,C are initially exterior. Use
the same support coordinates, so U has components
(p/d(C),t/d(C)) in the outward-normal and signed tangent frame.
There is a single compact connected family carrying the entire
scale range

    λ=d(C)/|P| from 0 to ∞

(with the obvious endpoints) and the following simultaneous
incidences. At every finite strictly positive λ, the missing C
is strictly inside the opposite pocket and p>0. There are
four actual contacts at the exact depth c of C with

    y(X−)<y(Y−)<y(C)<y(Y+)<y(X+),

where the two Y marks belong to the open gap J and the two X
marks to their complementary branches. Both distances |Y±−C|
are at least λ|P|. Moreover PQ passes through any *one*
prescribed convex combination Z of X−,Y−,C,Y+,X+.
One may for instance take Z=Y+ to put a genuine mark on the
ray while the square's predicted corner is displaced vertically
by at least λ|P|. At λ=0, P is strictly exterior and C genuine,
while at λ=∞, P=Q and C is strictly exterior in the closed
pocket. Only weak order of the four returns is asserted at
the limiting scales. The collinearity equation is vacuous at
P=Q.

Here are details, first over 0<a≤λ≤b<∞. Use the two opposite
angles ±θ₀ for some θ₀ strictly below π/2 and so close to it
that δ sin θ₀>L cos θ₀, with L bounding all ordinates on the
closed Jordan disk and pocket. Over [a,b]×[−θ₀,θ₀] impose

    U=(cos θ,sin θ)/λ

in these coordinates. The proper odd degree on Ω gives
a compact zero set with odd degree over every parameter.
This keeps c strictly below W, since p>0. At each root C
is strictly in the pocket, so each of the vertical half-rays
up and down from C crosses the boundary with degree one mod
two. No such hit is on the straight edge. Equivalently use
the residual x(J(v))−c restricted to y(J(v))>y(C) or to
y(J(v))<y(C). Each restriction has odd scalar degree by
the Jordan winding formula counted on the corresponding
ray. The endpoints of J have x=W and the restrictions are
clopen on the roots. In particular no regularity of any
vertical fiber is needed. This gives Y+,Y− independently.
For each Y+, the scalar test on A+ selecting X+ with greater
ordinate also has odd degree. Move the target Y+ along
the open gap to the reference near J(0) from §2. This keeps
the strict order clopen because of disjointness, and at the
reference all roots have the prescribed order and total
degree odd. The same proof applies for X− below Y−.

Thus adding the four parameter tests gives odd localized
degree at each (λ,θ). For completeness, the multiplication
rule here is for triangular tests. At each stage the preceding
root fiber is compact. On the product of an isolator for
those roots with the interval for the additional variable,
restrict to the specified strict signs. No new root lies
on the boundary. Perturb the preceding tests within that
isolator to finitely many regular zeros, with no boundary
zeros during the perturbation, using a smooth approximation
and a regular value in parameter charts (the pair cylinder
has the usual smooth parameter coordinates). Every new
base zero is sufficiently near an old one for the restricted
scalar degree to persist, by compactness and local isolation.
Now excise to small disjoint neighborhoods of the finitely
many perturbed roots, freezing the last test at each root,
and multiply the resulting product degrees. Modulo two this
preserves the preceding odd total. Iterate in the displayed
order. The argument uses no smoothness of Γ.

Finally adjoin θ as a variable and the test

    cos θ y(Z)+sin θ c.

It is strictly negative and positive respectively on the two
angle ends for every marked root. Interpolate this last
residual to θ, keeping all other tests. There are no boundary
zeros, so the localized degree at each λ is again odd by the
product rule at θ=0. Consequently a compact connected set of
marked roots spans [a,b] by clopen degree selection. This
step uses the full marked degree and not just a surjection
of a chosen connected subset.

Take a Hausdorff subsequential limit over [1/j,j], keeping
the parameter λ/(1+λ), θ, B,M and all marks. The ambient
space is compact using closure Ω. The limit remains compact
and connected, and hits every scale. The sum |P|+d(C) has a
uniform positive lower bound there by square exclusion, since
vanishing would give P=Q and C∈J at a noncollapsed square.
Thus the scale endpoint descriptions are exact. At finite
positive scales the angle remains strictly outward and C in
the open pocket, so the strict inequalities hold by
disjointness, and at λ=0 the positive lower bound on |P|
again gives p>0. At λ=∞ the closed pocket may include the
straight support. This construction needs only the odd
positive-ray input. The transfer selects its own members at
λ=0. It need not meet a preassigned barrier component K.

## 5. Two actual-triangle tests on a common vertical

Use instead the fixed target angle θ=π/4 throughout §4, omitting
the last scalar test and keeping the four ordered marks. Write
complex coordinates in the normalized plane (Q=0, x=−Re).
Then P=p+ip and at finite scales

    C=−c+i(2p+b),   B=−b−ic,   M=−(c+p+b)+i(p+b−c).

In particular the following two points are vertically aligned
with C on every member of this connected family.

    Y=−iB=−c+ib,       Z=M/(1+i)=−c+i(p+b).

At λ>√2 the entire vertical segment CY has length 2p<d(C)
and lies in the pocket since x=c<W. For all finite λ≥0 we
still have c<W and p>0. Thus either Y hits the open gap J
at some λ in [0,2] (a genuine right triangle Q,Y,B), or Y
remains strictly in D on that truncated transfer all the way to the genuine C at λ=0.
Indeed any transition from D to its complement forces a
boundary mark by connectedness. To avoid a possible shortcut
via the straight support at infinity, apply this argument on
a spanning continuum for 0≤λ≤2, obtained by the same Hausdorff
limit over [1/j,2]. Likewise either Z hits J (a genuine
right triangle Q,Z,M) or Z stays strictly in D down to λ=0.
These two hits need not occur together. Even in the latter
case one cannot conclude that the whole vertical segment
remains in D, because of possible additional contacts.

There is a strict additional endpoint conclusion. If Y never
hits J on the truncated transfer then y(Y−)<b throughout it.
This holds at λ=2 by |Y−−C|≥d(C)>2p, and equality would give
the excluded hit. Thus at λ=0 a second genuine point Y− on the
open gap is strictly below the ordinate b of −iB, even though
the general weak limit in §4 would allow Y−=C. Moreover
y(X−)<y(Y−) still holds there, since c<W separates Y− from
the ends and the complementary arc is disjoint. If instead
only Z is known to avoid J, one obtains y(Y−)<p+b by the
same argument.
