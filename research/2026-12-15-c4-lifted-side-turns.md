# C4 · Lifted side turns and four contacts at the exchange length

Assume one positively parametrized, square-free Jordan curve Γ. Use the
[cyclic charges](2026-12-15-c4-cyclic-charges.md), including the odd
side degree and the signed incidence calculation linked there. The degree
and Jordan arguments here are **paper-level**. Lean verifies the
[finite rotation step](../SquarePeg/CyclicTurn.lean) and the independent
[exact chord length and crossing theorems](../SquarePeg/ExchangeChord.lean).
C4 and ROOT remain open.

**Claim.** For every [exact exchange carrier K](2026-12-15-c4-exchange-length.md)
of length e there is a genuine rectangle with its directed short side
AB in K, strictly longer adjacent side, and cyclic order 0123 on Γ.
All four real chord turns are exactly π/2. There is also a genuine
rhombus with AB in K and acute angle at A, and another realization
with obtuse angle there. Separately, the short side of such a rectangle
can be required to contain any given interior point, or have any given
forward parameter offset in (0,1). These last two prescriptions each
replace the constraint AB ∈ K.

## 1. Labels for a path with singular end

Keep the notation of the cyclic charges note. Start with a path from
i to either 1 or −1 avoiding 0 and ±1 in the interior, with continuous
argument ψ of k starting at π/2. On genuine roots with aligned order
put σ=1 for 0123 and σ=−1 for 0321. Lift the parameters of the
perimeter vertices, starting at any representative s₀, by
sⱼ₊₁=sⱼ+σdⱼ, where dⱼ is the gap in the specified direction along Γ
from Wⱼ to Wⱼ₊₁. The four positive gaps sum to one and s₄=s₀+σ.

Use the [chord angle lift Θ](2026-12-14-c4-fixed-triple-winding-labels.md)
in radians. It satisfies Θ(s+1,t)=Θ(s,t)+2π. Write

    Tⱼ = Θ(sⱼ,dⱼ) for σ=1,     Tⱼ = Θ(sⱼ,1−dⱼ) for σ=−1,
    T₄ = T₀+2πσ,
    θⱼ = ψ for j even,          θⱼ = π−ψ for j odd.

The four directed sides are v, kv, −v, −kv. Therefore

    Tⱼ₊₁ − Tⱼ = θⱼ + 2πmⱼ,        Σ mⱼ = σ−1.

The integers mⱼ are independent of the initial lift, locally constant
on the genuine distinct roots, including at real nonsingular k, and
take only finitely many values on each compact marked root set.
They record turns of successive directed chords. They do not specify
every winding of the arcs between vertices.

## 2. Path independence with labels

Localize each edge degree to x=(σ,m₀,m₁,m₂,m₃). The perimeter
contraction of §2 of the cyclic charges note still gives Σⱼ qⱼ(x)=0.
All marked roots stay away from total collapse since the markers
during contraction lie in the convex hull of the vertices. An aligned
root cannot approach the terminal coefficient without total collapse,
by the nonadjacent merger argument of §4 there. The four equations
requiring genuine vertices remain in force, so the labels divide the
compact homotopy roots into clopen pieces throughout.

To compare two paths, follow the first backwards from its singular
end to i, then the second forwards to its singular end. Use an
**interval**, even when the two ends are the same. Normalize ψ to π/2
at the join. No argument on a coefficient loop is required. Isotope
the marked disk to a round disk with central mark as in §1 of that
note. A joint Θ exists over the isotopy, since the product of the
isotopy interval with ℝ × (0,1) is simply connected and no chord
vanishes there. Its translation increment stays 2π. The two terminal
mergers remain excluded by order throughout. Intermediate curves can
have squares at the join, which is an interior parameter. The final
round circle has no marked roots. Thus each localized degree vanishes
on the combined interval. On the original curve the join is root-free,
so additivity and reversal give equality for each label on the two
paths, even with different terminal signs.

The same comparison with a finite singular end works on edges 0 and
2 for paths ending at infinity, interpreted on a half-open interval.
Indeed |v| ≤ diam(Γ)/|k| on genuine configurations. During the
isotopy use the common diameter bound and positive minimum distance
of the mark to the moving curve, then truncate before the infinite
end uniformly. No limit of ψ there is needed.

## 3. Only the forward zero tuple can carry odd charge on a fixed orbit

Rechart by making W₁ the new start and using −1/k. Its chosen argument
is π−ψ. The continued chord angles have Tⱼ₊₄=Tⱼ+2πσ. Thus σ is
unchanged and the tuple shifts left by one place, denoted by R.
Using the signed rechart and path independence gives

    qⱼ(x) = −qⱼ₋₁(Rx).
    w(x) − w(Rx) + w(R²x) − w(R³x) = 0,    w(x)=q₀(x).

Take the finite rotation closure of the label supports of all four
edges on one finite path, filling absent charges with zero. The total
of w is odd by §4 of the cyclic charges note. A four-element orbit
has even sum by the displayed equality. On a two-element orbit the
two weights agree, so its sum is even too. Thus a fixed label has
odd charge. Its four integers agree and sum to σ−1, forcing σ=1
and all four zero. This is precisely the arithmetic verified in
`SquarePeg.CyclicTurn.forward_zero`. There is only one such tuple.

Consequently the forward zero tuple carries odd base charge on every
path above, including k=ir, 1≤r<∞. On finite paths the long-gap
conclusions of §3 there also apply to this tuple alone. Take the
noncollapsed configurations of this label together with all four
collapsed faces. This is closed by local constancy away from collapse
and exclusion of partial mergers. The same clopen localization applies
because marked homotopy roots on the piece being counted stay off
the faces. This does not transfer a label to a different triple family.

## 4. From a mark to any fixed offset and to K

Write A=γ(s), B=γ(s+t). For interior z the odd charge gives an actual
base segment containing z, so |AB| ≥ 2 dist(z,Γ). Now use the collar
and marker elimination of [§28 B][incidence] on this clopen label.
In detail, lift the change in angle about z on the forward arc to
Φ(s,t), with end values 0 and 2π. Segment incidence is exactly the
union of odd levels α of π. After eliminating the two collar variables
and the positive-slope parameter along AB, the transverse equation
is a positive multiple of −sin Φ, which has the sign of Φ−α locally.
Modulo two the charge is the sum of the degrees of

    (Φ−α, g(W₃), g(W₂))

on the labelled roots in (s,t,u), with u the path parameter. This
product and excision calculation uses only neighborhoods of roots.
There are finitely many relevant levels by compactness of the closed
chord cylinder. Interpolate Φ to 2πt. Throughout, all odd levels
stay off common end collars, hence |AB| has a uniform positive lower
bound there. This excludes escape at the infinite coefficient end.
For finite ends use the aligned merger exclusion. The initial square
end is always excluded. In particular the labelled homotopy roots
are compact in the open domain and the localization persists. Only
α=π remains. Moving the cut from t=1/2 to any fixed t₀ in (0,1)
preserves parity by the same argument. Eliminating the cut equation
gives odd degree in (s,u) for every such t₀.

For any small δ>0 consider these labelled roots over [δ,1−δ]. They
form a compact set. The degree of a clopen part on the fibers is
locally constant by isolating its compact fiber from the complementary
fiber, then using compactness and homotopy invariance nearby. If no
component met both end fibers, compact quasicomponent separation
would give a clopen partition with each part missing one end. Indeed
each component meeting the first fiber has a clopen neighborhood
missing the second, and a finite subcover suffices. Both parts would
have zero degree throughout, impossible. Thus one connected component
spans the interval.

Choose δ so both end collars miss K. Project the spanning component
to ordered chords and join one point in each end fiber vertically
to the corresponding cylinder end in midpoint longitude. By
`sweep_meets_carrier` this connected set meets K. The added segments
miss K, so a genuine labelled root has its own directed AB in K.

## 5. Geometric consequences and obstruction

For k=ir the root is a strict tall rectangle in positive cyclic order
with the stated lifted turns. At K we obtain

    |AB|=e,    r>1,    e √(1+r²) ≤ diam(Γ).

In particular diam(Γ)>√2 e. At this fixed e all such aspects stay
uniformly above 1 by compactness and square exclusion. The two unit
quarter arcs from i to 1 and to −1 instead give noncollinear rhombi
with all four sides e, with the two asserted angle ranges at A.
These use separate roots. For prescribed offsets t tending to 1,
the other vertices lie in the shrinking complementary arc from B
to A by order, so all four vertices collapse by uniform continuity.
Thus odd degree with controlled real turns is compatible with collapse
at these offsets.

The exact carrier supplies one common scale to the rectangle and
rhombus conclusions and to the [right-triangle transfer](2026-12-15-c4-exchange-length.md).
Their points of K may differ. Even the same base alone would leave
the translated contacts at different coefficients. There is no
continuation here to k=i at positive scale, or localization of the
shrinking configurations to a prescribed hollow cap with controlled
radial returns. That is the remaining C4 obstruction.

[incidence]: https://github.com/Ccampbellwitt/SquarePeg/blob/d26b3606858dd4f8d32dfff96e9c0d24fb4d2d17/research/2026-12-14-c4-essential-descent-countermodel.md#28-exact-adjacent-side-signed-degree-transfer-and-the-unique-collapse-spanning-carrier
