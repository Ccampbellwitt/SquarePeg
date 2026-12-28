# Inscribed squares from the motion of two corners

27 December 2026. This supplement continues Chord Families. The general square peg problem remains unresolved here. A square requires four distinct points on the boundary. Its edges can leave the domain. The arguments require no differentiability of the curve. Sections 1–3 explain the main Lean result and two external inputs. Sections 4–6 give further paper deductions.

## 1. A test involving a single interior point

Let Γ be a Jordan curve bounding the open domain Ω. Fix O in Ω and r = dist(O,Γ). Write κ = 1+√2 and set

    E = {Z ∈ Ω : |Z−O| ≥ √5 r}.

**Motion theorem.** If Γ inscribes no square, some compact connected subset of E contains a point at distance at least κr from O and two points separated by at least r/√10. Consequently, if every connected component of E reaching radius κr or beyond has diameter strictly less than r/√10, Γ inscribes a square.

The threshold concerns displacements of one labeled corner between two placements. It gives no lower bound on the side of the square eventually obtained. For the test one may use any positive lower bound for r in place of r throughout. A compact connected set is contained in one connected component even if that component is not closed in the plane. The formulation using compact subsets in Lean also covers cases where the supremal diameter is not attained.

## 2. Moving the angle while the corners remain inside

Take a counterclockwise parametrization γ of period 1, continuous and injective modulo 1. For a base with U=γ(z), V=γ(z+h), 0<h<1, form the square with cyclic vertices U,V,Q,Y. Multiplication by i rotates by a positive right angle.

    Y = U+i(V−U),       Q = V+i(V−U),       F = ρ(Y),       G = ρ(Q).

Here ρ is signed distance to Γ, positive in Ω. A simultaneous zero of F and G is a square. Suppose no square exists. The normalized complex number H=(F+iG)/|F+iG| is defined on the whole open cylinder of ordered pairs.

The two winding inputs are the same as in ChordFamilies.md, section 2. The [Jordan winding theorem](https://www.math.ntnu.no/emner/TMA4175/2011v/continuousLogs2.pdf), stated as Theorem 1 in the notes, gives total argument increase 2π about each interior point. [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340) gives odd degree of H on a generating loop. Reversing the two residual signs together has no effect on degree. The loop at h=1/2 generates the cylinder, and the nonzero degree means it admits no continuous real argument. These inputs enter the geometric Lean theorems explicitly as Positive and wrap. Their derivations from the Jordan curve hypothesis are external.

**Connected sweep.** Fix k>0. Let X be any nonempty compact connected metric space. The center P and the requested angle θ may depend continuously on x in X and on both boundary parameters. Require them to lie in Ω and (0,2π), respectively, on the entire product with the pair torus, including coincident parameters. There is a compact connected family of (x, ordered pair), projecting onto X, with G=kF>0 and with the prescribed directed angle from U−P to V−P. The proof uses the actual argument increment along the indicated boundary arc before passing to the direction modulo 2π.

Indeed on a compact band l ≤ h ≤ 1−l, the [connected level theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/892366500f6756f55698ac64aad3c16e60ddf1f0/SquarePeg/PhaseLocalization.lean) applied to H gives a compact connected family S spanning the two ends at the direction of 1+ik. This says exactly G=kF>0. For the scalar function on X×S take the continuous change of argument of γ−P along the base arc, minus θ. At gaps 0 and 1 that difference would be strictly negative and strictly positive, respectively. Continuity of lifted increments and compactness allow a common sufficiently small l>0. Thus one point of S at each end gives the two strict signs uniformly for all x. The repository's [continuum projection theorem](https://github.com/Ccampbellwitt/SquarePeg/blob/892366500f6756f55698ac64aad3c16e60ddf1f0/SquarePeg/RootProjection.lean) gives a compact connected subset of the zero set projecting onto X. Its image under the continuous ordered-pair map is the required family. See inside_band, moving_ends and moving_angles.

A connected set projecting onto all parameters need not give a continuous choice of a single chord at each parameter. Nothing below makes that choice.

## 3. A displacement estimate

Translate O to zero. Apply the sweep with k=1 and prescribed turn π+x, 0 ≤ x ≤ π/2. Write a=|U|, b=|V| and B(Y,Q)=Re(Q conj Y)+Im(Q conj Y). For each placement direct expansion gives

    |Y|² = 2a²+b²+2ab(cos x+sin x),
    |Q|² = a²+2b²+2ab(cos x+sin x),
    B(Y,Q) = ab(sin x−cos x).

Both radii are at least √5 r throughout since a,b ≥ r and cos x+sin x ≥ 1. At x=π/4 they are √2 a+b and a+√2 b, both at least κr. Denote any two placements at the ends x=0 and x=π/2 by − and +, respectively. Their base radii may differ. At either end both corner norms are at most √5 ab/r. For example dividing |Q|² by a²b² gives 1/b²+2/a²+2/(ab) ≤ 5/r².

By real bilinearity and |B(Y,Q)| ≤ √2 |Y| |Q|,

    a₊b₊ + a₋b₋ = B(Y₊,Q₊)−B(Y₋,Q₋)
                     ≤ √2 (|Y₊−Y₋| |Q₋| + |Y₊| |Q₊−Q₋|)
                     ≤ (√10/r) (a₊b₊ + a₋b₋) max(|Y₊−Y₋|, |Q₊−Q₋|).

Cancel the positive sum. At least one displacement is at least r/√10. The projection of the entire compact connected family onto that same corner is compact and connected, stays in E, and contains its position at x=π/4. This proves the theorem. The Lean files Polar, WidthBound and Spread give the identities and inequalities, then forced_motion and square_of_small_regions.

## 4. Two refinements on paper

**Varying the angular range.** Fix 0<δ≤π/4 and restrict x to [π/4−δ,π/4+δ] in a new application of the sweep. Put

    m(δ) = √(3+2√2 cos δ).

Both predicted corners stay at radius at least m(δ)r. At either endpoint the upper bound for their norms is now m(δ)ab/r by the same division as above. The first line of the displacement estimate has the additional factor √2 sin δ on the sum of products. Thus at least one of the two connected images reaches κr and has diameter at least

    r sin δ / m(δ).

The threshold m(δ)r approaches κr quadratically as δ decreases to zero, while the forced diameter decreases linearly. This gives a separate test at every δ. The Lean end theorem uses δ=π/4.

**Angular extent even in a tall region.** Let R=max{|Z−O| : Z∈Γ}. Every interior radius is strictly less than R, since the ray goes on to hit Γ. Divide B by |Y| |Q|. At the two endpoints of the full sweep the resulting values have opposite signs and absolute values strictly greater than r/(√5 R), using the upper bound √5 ab/r for one factor and R for the other. The normalized expression equals cos φ+sin φ for φ=arg Q−arg Y. It is √2-Lipschitz in circular distance, measured in radians. By the triangle inequality for differences of arguments, at least one labeled corner changes direction by more than

    r/(√10 R) radians.

Its connected image lies in E and reaches κr. Thus even regions of large radial diameter can fail the angular test. This argument permits repeated intersections of a ray with Γ.

## 5. A single open family for all centers, angles and positive ratios

The next strengthening uses ordinary integer degree for proper maps of oriented surfaces. It is a paper argument. Unlike the compact sweep in section 2, this family allows the ratio G/F to vary. It gives a path connected open set of placements, without any claim of a continuous section assigning a placement to each triple.

**Claim.** There is one path connected component D of {F>0,G>0} in the open pair cylinder such that, for every O∈Ω, every θ∈(0,2π) and every k>0, D contains a pair with true turn θ about O and G=kF. The same component works for all three choices.

Orient the source in the order (h,z), with z increasing counterclockwise in the parameter circle. The map (h,z) ↦ (h,H) from the open pair cylinder to (0,1)×S¹ is proper because it preserves h. It has degree b≠0, the winding on the half-gap loop. Indeed deform the second coordinate to H(1/2,z) by interpolation of its gap, keeping the first coordinate fixed. This is a proper homotopy, and the resulting product has degree b. Restrict the target to the open first quadrant of phases and take its full preimage. In the increasing angular chart of that quadrant the restricted map is (h,arg H) to (0,1)×(0,π/2) and still has degree b by locality.

The components of the preimage are open and path connected since it is open in a surface. Each component is relatively closed there, so each restriction is proper. Only finitely many components can meet a fixed fiber because the fiber is compact and the components give an open cover. By additivity at this fiber one such component D has nonzero degree.

Let T_O(h,z) be the true turn about O. On D deform (2πh,arg H) to (T_O,arg H) by linear interpolation in the first coordinate. The output is allowed to leave the target strip. For any fixed target (θ,arctan k) strictly in the strip, all preimages during this homotopy remain in a compact subset of D. Indeed the first coordinate tends uniformly to 0 and 2π at the respective ends. Away from those ends a limiting pair still has phase strictly inside the quadrant, hence lies in D by relative closedness. Homotopy invariance of the local degree at the target therefore applies, and its nonzero value forces a hit. Equivalently one can restrict the homotopy to the inverse image of the open strip, where it is proper. This proves the claim. The same argument allows a center varying continuously with both parameters on the full torus, provided its image lies inside Ω.

**A fixed pair of interior regions.** Now fix O. Restrict this last map on D to the open target rectangle

    π < T_O < 3π/2,      0 < arg H < π/2.

As before the full preimage has nonzero degree. Choose a path connected component D₀ with nonzero degree. Its image is the entire rectangle. In particular the points Y stay in one fixed component of {Z∈Ω : |Z−O|>√5 r}, and Q in one fixed component of the same set, possibly the same component. These two choices work throughout the rectangle. The closure of D₀ is compact in the open pair cylinder by the uniform end bounds for T_O. Its image covers the closed rectangle when H is recorded in the closed first quadrant. Thus, at every angle in the closed interval, both types of single boundary contact occur in the closure of this same family. They cannot coincide under square exclusion. At the angle 225° both labeled corners have radius at least κr in either contact.

The same D₀ can meet any continuous target depending on the pair, provided the target stays in a compact subset of the open rectangle. Interpolate the target from a constant to the desired function along line segments. Its entire range then lies in a compact subrectangle. Properness on D₀ confines the roots to a fixed compact set, so the degree remains nonzero. For example, a compact connected subset of the closure at angle 225° meets both contact axes. To see this, take the closure of the pairs in D₀ at that angle. It meets G=exp(ℓ)F for every continuous ℓ on the pair torus by the varying-target argument. Apply the clopen separation lemma axis_bridge from SquarePeg/ArcReturnBridge.lean on this compact set with F,G nonnegative. This retains the same two interior regions in the limiting contacts.

For a further restriction, take any p∈D and use Y(p) or Q(p) as center at that placement. The directed angle of the base as viewed from either remaining square vertex is 45°. Therefore each of the continuous functions T_Y and T_Q on D lies in π/4+2πℤ and is constant there. This fixes two integers for the same global family. Substituting those moving centers directly into the degree homotopy would be invalid because they approach the boundary at collapsed pairs.

## 6. Other results and the unresolved step

* Scaling.md derives two simultaneous contacts under a single dilation factor, once with factor below 1 and once above 1. SquarePeg/ArcReturnScaling.lean proves the implications using the winding inputs.
* Degree.md computes the signed degrees at 45° and 225° and gives a radial example passing both fixed-angle tests at one center. The same example fails the displacement requirement in section 1. Its exact arithmetic checks and numerical diagnostic are in PeakCheck.py.
* Slit.md gives a geometric proof for a thin circular band with a wedge removed. SquarePeg/ArcReturnSlit.lean proves the geometric obstruction from explicit metric assumptions. This addresses the example left by ChordFamilies.md, section 9.
* Visibility.md proves the tangent and short-return conditions on paper. In particular, at all interior points off at most one line, an inward chord must occur perpendicular to a radius at one of its endpoints. This means tangency to a centered circle, with no assumption of a tangent to Γ.

The open family D₀ provides many inward placements and limiting placements of each separate contact type. Neither the degree nor the displacement estimate proves that any pair has F=G=0. Likewise, two simultaneous dilations on opposite sides of 1 may belong to separate sets of scaled solutions. The missing step is to exclude the separation for general Jordan curves while keeping the base endpoints distinct. No priority claim is made.
