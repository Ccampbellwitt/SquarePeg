# Square Peg Conjecture — Rounds 397–400: Angular slip, an antipodal screen, and centered-chord geometry

20 October 2026. **Status:** Rigorously derived consequences of known square-envelope and odd-wrapping results, and an exact rational counterexample to an overstrong geometric exclusion. The unrestricted conjecture remains open. No enumeration of inscribed squares.

## 1. Square-envelope angular-slip theorem

Let D be a bounded Jordan domain with boundary C. By Hugelmeyer, *Inscribed squares and relation avoiding paths* (2023), Theorem 1, if C has no inscribed square then there exists a square envelope e1,e2:R→Ext(C), with w=e2−e1 nonzero, completed corners p1=e1+Jw and p2=e2+Jw in Int(D), |w(t)|→0 at both infinite ends, and the closed loop that follows e1 forward and e2 backward with straight connecting segments has winding +1 around any fixed interior p for all sufficiently large truncations.

Choose an orientation-preserving Jordan–Schoenflies homeomorphism H:R²→R² sending D onto the open unit disk and C onto S¹. The functions H(e1(t)),H(e2(t)) are nonzero, so they have real continuous angular lifts θ1(t),θ2(t). Put Δ(t)=θ1(t)−θ2(t).

The envelope is bounded: the interior points p1,p2 lie in bounded D, and |w|=|p2−p1|≤diam(D); hence ei=pi−Jw belong to a common compact set. As |w(t)|→0, we have |H(e1(t))−H(e2(t))|→0 by uniform continuity of H on that compact set. Moreover, the distance from ei to C tends to 0, because pi lies in D and |pi−ei|=|w|; hence |H(ei(t))|→1. Therefore exp(iΔ(t))→1 at both ends. Since Δ is continuous, its real limits exist and belong to 2πZ. Write Δ(−∞)=2πm−, Δ(+∞)=2πm+.

For large T, the short connecting segments between e1(±T),e2(±T) avoid p, so their H-images avoid the origin and have vanishing net angular change as T→∞. H preserves winding. The winding +1 of the closed envelope path thus implies

    1 = lim[T→∞] [Δ(T)−Δ(−T)]/(2π) = m+−m−.

Therefore **Δ(+∞)−Δ(−∞)=2π**, and Δ passes through an odd multiple of π at some finite time t. In particular the normalized H-images of exterior endpoints become antipodal:

    H(e1(t))/|H(e1(t))| = −H(e2(t))/|H(e2(t))|.

**Antipodal-screen criterion.** If a chosen Schoenflies homeomorphism H has the property that there exist *no* pairs of exterior points e1,e2 with antipodal H-angles and both completed opposite-square corners in Int(D), then C has an inscribed square. This is a conditional geometric sufficient criterion, NOT asserted for arbitrary D.

The theorem is a repackaging of the known square-envelope necessity plus a lift argument. It is not a solution to the general conjecture.

## 2. Centered-chord dominance: a one-scale geometric square-existence criterion

Assume D is star-shaped with respect to p=0, and its boundary admits the continuous positive radial parametrization γ(θ)=ρ(θ)uθ, uθ=(cosθ,sinθ). For a unit direction u define

- central chord length L0(u)=ρ(u)+ρ(−u);
- maximal parallel chord length L(u)=sup{|x−y|:x,y∈cl(D), x−y is parallel to u}.

Because D is star-shaped, its central chord is contained in cl(D), so L(u)≥L0(u).

**Theorem.** If L(u)=L0(u) for every direction u, then C has an inscribed square.

Proof: Suppose C is square-free. In Hugelmeyer's completed-square map for chord pairs γ(θ),γ(θ+α), choose α=π. Its winding as θ goes around S¹ is odd, and therefore the zero-free image must enter the negative-negative quadrant. Thus for some θ both square-completed corners c,d lie in Int(D). But the original chord γ(θ)γ(θ+π) has length L0(u), and cd is its translated, parallel opposite side with the same length. Since c,d are interior, they can be extended by a small distance in the ±u directions while remaining inside D, giving a parallel chord strictly longer than L0(u). That contradicts L(u)=L0(u). QED.

A complementary direct proof starts with a square envelope and radial Schoenflies homeomorphism and uses the antipodal screen.

**Necessary condition for a hypothetical square-free star-shaped curve:** there exists a direction u with L(u)>L0(u), and indeed a centered antipodal boundary chord whose completed opposite corners are simultaneously inside D. This follows from odd winding at α=π.

**Centrally symmetric convex bodies** satisfy L=L0: if x,y∈D and y−x=su, then by central symmetry −x,−y∈D, and convexity implies ±(su/2)∈D. Thus the centered chord is at least as long as the shifted chord. This recovers a known class by a counting-free argument.

The condition may be restrictive for nonsymmetric convex bodies; it is not claimed to be necessary.

## 3. Exact counterexample: convexity alone does not forbid antipodal completion

Consider the convex domain (interior of a triangle) with vertices

    (−2,2), (2,2), (0,−1/10).

The origin is strictly inside. Its horizontal cross-section at height y∈(−1/10,2) is |x|<a(y), where a(y)=2(y+1/10)/(21/10).

Take the two *exterior* points e1=(−1/2,0), e2=(1/2,0). Their H-angles for the radial straightening about the origin are antipodal. Their completed square corners are c=(−1/2,1), d=(1/2,1). At y=0, a(0)=2/21<1/2, so e1 and e2 are strictly outside. At y=1, a(1)=22/21>1/2, so c and d are strictly inside.

Even the centered *boundary* chord a=(−2/21,0), b=(2/21,0) produces c=(−2/21,4/21), d=(2/21,4/21), strictly interior. The half-width of the triangle at y=4/21 is 122/441; the strict margin is 122/441−2/21=80/441.

The central horizontal chord has length 4/21, whereas a horizontal chord near the top has length approaching 4. Thus L(horizontal)>L0(horizontal) by a large margin. The example rigorously refutes the tempting but false universal assertion that convexity prevents an antipodal exterior side with an interior opposite side.

All of these comparisons use rational arithmetic and can be reproduced with `square_peg_round397_400_angular_slip.py`.

## 4. A practical refinement: critical-angle screens

Define the admissible exterior-side set

    A_D={(e1,e2): e1,e2∈Ext(D), e1≠e2, e1+J(e2−e1)∈Int(D), e2+J(e2−e1)∈Int(D)}.

For a Schoenflies straightening H, map (e1,e2) to the relative phase

    Ω_H(e1,e2)=[H(e1)/|H(e1)|] conj[H(e2)/|H(e2)|] ∈S¹.

A square envelope forces Ω_H to traverse the entire circle, with an **integer-one angular slip** between the two degenerating ends. Consequently:

- If Ω_H(A_D) omits even one point of S¹, then C inscribes a square.
- Mere surjectivity of Ω_H on A_D is not enough: the envelope requires a *single continuous degenerating path* whose lifted phase changes by one full turn.

This is a useful candidate geometric invariant, but absent a general forbidden angular phase or a no-slip theorem for arbitrary Jordan domains, it does not settle Toeplitz's conjecture.

## 5. The next nontrivial obstruction

The new target is the topology and geometry of A_D under Ω_H. A potential universal theorem would rule out degree-one slip paths within A_D, even for domains where Ω_H(A_D)=S¹. Such a theorem must use the rigid relation between the exterior and interior sides of the same square. The convex triangle stress test shows that forbidding antipodal configurations *pointwise* is too strong in general.

Primary source: Cole Hugelmeyer, *Inscribed squares and relation avoiding paths*, arXiv:2301.01340 (2023), Theorem 1 and Lemma 1, https://arxiv.org/html/2301.01340 . The general conjecture remains open in the 2026 Greene–Lobb publication, *Square pegs between two graphs*, DOI:10.4171/CMH/619.

## 6. Strengthening: angular slip is Euclidean about **every** interior point

The Schoenflies normalization in §1 is not needed. Fix any p∈D. Because exterior endpoints stay outside D, |e_i(t)−p|≥dist(p,C)>0. Choose continuous lifts θ_i(t)=arg(e_i(t)−p) and set Δ_p=θ_1−θ_2. The two exterior endpoints approach each other at each infinite end, so exp(iΔ_p)→1 there. As above, Δ_p has limiting values in 2πZ. The winding-one condition *around this particular p* implies

    Δ_p(+∞)−Δ_p(−∞)=2π.

Hence at some finite t the vectors e1(t)−p and e2(t)−p point in opposite directions. Equivalently, **p lies on the open segment (e1(t),e2(t))**.

Because the same envelope has winding +1 around *every* p∈D, this holds for every interior point p (the critical parameter t may depend on p):

> **Exterior-side sweeping theorem.** If a Jordan curve were square-free, it would have a square envelope whose exterior side segment sweeps across every point of its interior, despite shrinking to length zero at both ends.

This is a necessary condition derived from Hugelmeyer's theorem, not a statement that an arbitrary curve has such an envelope.

## 7. A universal fatness certificate, with exact sharp threshold √5

**Theorem.** Suppose D is a Jordan domain and for some p∈D and radii r,R>0,

    B(p,r)⊂D⊂B(p,R),   R/r≤√5.

Then ∂D has an inscribed square.

**Proof.** Assume there is no square. A square envelope exists by Hugelmeyer. By the exterior-side sweeping theorem (§6), at some time its outside segment [e1,e2] contains p. Let u be its oriented unit direction and write e1=p−a u, e2=p+b u, with a,b≥r because these endpoints lie outside D⊃B(p,r). Put s=a+b≥2r. The opposite two completed corners are

    q1=p−a u+s Ju,    q2=p+b u+s Ju.

Their distances from p satisfy

    |q1−p|=√(a²+s²)≥√(r²+4r²)=√5 r,
    |q2−p|=√(b²+s²)≥√5 r.

Since R≤√5 r, neither completed corner can be inside D⊂B(p,R), contradiction. QED.

This holds for **all** Jordan curves satisfying the ball sandwich, including nonconvex and arbitrarily rough curves. It needs no tangent, finite variation, graph representation, square counting, or computational winding evaluation. It is a special-case corollary of the established square-envelope theorem.

**Why √5 is the precise threshold of this ball-sandwich screening argument:** a=b=r gives the limiting pointwise configuration of an exterior side of length 2r crossing p and opposite vertices at distance √5 r. For any ε>0 choose a=b=1+ε and s=2a. The exterior points e1=p−a u, e2=p+a u are outside the unit disk, and completed points q1=p−a u+2a Ju, q2=p+a u+2a Ju have radius √5 a. We can build a continuous positive radial function ρ(θ)≥1, with ρ(0)=ρ(π)=1 and narrow outward bumps centered at angles arg(q1−p),arg(q2−p) of height greater than √5 a. Its domain is a Jordan domain containing the unit disk, bounded by a concentric disk of radius arbitrarily close to √5, and with an exterior antipodal side whose two completed corners are strictly inside. This is **not** a square-free curve; it shows the √5 cutoff cannot be increased by the pointwise disk-sandwich argument alone.

The asymmetric convex triangle in §3 fails the concentric-ball condition at the displayed interior point, despite itself having inscribed squares by established theory. Thus the new fatness theorem is valuable but not universal.