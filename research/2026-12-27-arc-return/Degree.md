# Scaling about an interior point and swapping the two sides

Paper argument. These assertions are not a Lean verification. The proof uses ordinary integer Brouwer degree with excision, homotopy invariance, coordinate changes and the boundary winding formula in dimension two. It needs no genericity or smoothness of the Jordan curve. Section 5 gives a Jordan curve testing the limits of the argument.

## 1. Setup and conclusions

Translate a given interior point to 0. Use the counterclockwise orientation of a Jordan curve Γ and continuous signed distance ρ positive in its bounded complementary component. For U,V on Γ write

    Y = (1−i)U + iV,                  Q = −iU + (1+i)V.
    A(U,V) = (Q,Y),                   A² = identity.

Suppose there is no square on Γ. Write b for the winding of the normalized ordered residual (ρ(Y),ρ(Q)) on the half-gap loop of distinct pairs in the positive parametrization. This b is odd by [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). The input needed in the argument below is b ≠ 0.

We seek actual contacts

    U,V,tQ,tY on Γ,        t > 0,         arg(V/U) = θ modulo 2π.

At θ = 225° the full radial incidence has degrees b and −b on 0 < t < 1 and t > 1, respectively. At θ = 45° the full degrees are the same. More precisely the latter degrees split as follows, with s = |V/U|.

| Sector at 45° | 0 < t < 1 | t > 1 |
| --- | ---: | ---: |
| s < 1/√2 | b | −b |
| 1/√2 < s < √2 | −b | b |
| √2 < s | b | −b |
| Total | b | −b |

Each entry forces an actual configuration. The four directions in each are distinct, as the formulas in sections 3 and 5 show. The two unbalanced sectors are extra constraints beyond the direct swap from 225°. These counts concern **all** lifts of the prescribed angular direction together. No claim is made that each sector realizes an individual prescribed real lift, or that its witnesses all belong to any particular earlier connected component.

## 2. The degree and its orientation

Orient the source as (Re U, Im U, Re V, Im V, t) and the target in the displayed order. Put z = V/U. For θ strictly between 0 and 2π consider the map

    (ρ(U), ρ(V), ρ(tQ), ρ(tY), Im(exp(−iθ) z))

on U,V nonzero, Re(exp(−iθ) z) > 0. Denote its local degree at zero by D below or above 1, restricting to the indicated open range of t. All its roots have the first pair and the scaled pair on Γ. Since Γ is compact and avoids 0 and A is invertible, the ratio of the Euclidean norms of the two vectors (tQ,tY) and A(U,V) bounds t above and away from zero. No zero can reach the angular-domain boundary, since z is bounded away from zero on Γ². A limit at t = 1 would be a square with distinct vertices. Thus the root sets are compact in the respective open domains, and one may take any bounded open neighborhoods isolating them there.

Use an orientation-preserving plane Schoenflies parametrization, taking the unit circle onto Γ. In a collar of Γ write each source variable in coordinates (x,α) meaning the image of (1−x) exp(iα), so x is positive inside. These coordinates reverse orientation for each point. Write the second pair of coordinates (y,α+h), where h is the forward parameter gap in radians. The restriction to h in (0,2π) loses no roots. In the order (x,y,h,α,t) the whole coordinate change preserves orientation. Indeed the two radial reversals cancel, the transformation of the angles from (α,h) to (α,α+h) has determinant 1 and the permutation from (x,α,y,h,t) to (x,y,h,α,t) is even.

Replace the first two outputs by x,y using straight interpolation. Each has the same strict sign as the output it replaces off its zero set. In the other outputs project U,V to x=y=0 by shrinking the normal coordinates. During this step use the same projection in the angular domain condition. Zeros already have x=y=0, so they are unchanged. Normal product reduction of degree now leaves (h,α,t) as the variables. Move the last output to the first remaining position by an even permutation. The angular output is now followed by (ρ(tQ),ρ(tY)), in that order.

For the chosen parametrization γ choose a continuous real lift p of the polar angle of γ on the real line, with p(α+2π)=p(α)+2π. Divide the angular test and its domain inequality by |z|. Replace p(α+h)−p(α) continuously by h via straight interpolation of the real values. At every stage λ use sin(φλ−θ) as the angular output and cos(φλ−θ) > 0 as its domain, where φλ is the interpolated value. This is periodic in α. The endpoint values at h=0,2π are 0,2π for every λ, so the angular equation in its moving domain stays uniformly away from both ends. The angular equation has cosine 1 there. For t choose fixed truncations t₀ small and T large. A single predicted point can vanish, so at the large truncation we use only a **single strictly negative residual**. Indeed the larger of |Q|,|Y| has a uniform positive lower bound by invertibility of A, so at T at least one residual is strictly negative. At t₀ both are strictly positive. On t=1 the residual vector is nonzero by square exclusion on all distinct pairs.

These bounds justify the moving-domain homotopy. More explicitly the joint root set is compact in the open domain in [0,1] times the source. At each λ one may enclose the fiber in a fixed relatively compact open neighborhood in the domain of all nearby parameters. Compactness excludes additional roots outside that neighborhood for sufficiently close parameters. Excision and fixed-domain homotopy invariance then give local constancy, hence constancy on the whole parameter interval.

At the final angular test the sole angular zero is h=θ, of positive sign. The remaining cylinder has orientation (α,t). Its low boundary is oriented by increasing α and its high boundary by decreasing α. The residual loop at either truncation has winding zero. At the large end it lies in the union of the two negative open half-planes, excluding the positive diagonal ray. At t=1 its winding is −b, since its two entries are reversed relative to the definition of b and a positive fixed gap is homotopic to the half-gap. Thus the low-boundary winding minus high-boundary winding is b on t<1 and −b on t>1.

## 3. Swapping the two pairs

The change of variables

    S(x,t) = (t A(x), 1/t),        x=(U,V)

is an involution. Its orientation is negative, since the real determinant of the invertible complex-linear block tA is positive and the last derivative is negative. It permutes the four boundary equations as (3,4,1,2), an even permutation. Its new ratio is

    g(z) = (1−i+iz)/(−i+(1+i)z),          g'(z) = −1/(−i+(1+i)z)².

On z = s exp(225° i) the new ratio has angle 45° and modulus (√2+s)/(1+√2s), always in the open middle sector. On z = s exp(45° i) one has

    g(z) = exp(45° i) (s−√2)/(√2 s−1).

Thus the balanced sector corresponds exactly to 225°, and the two unbalanced sectors correspond to one another at 45°. A ratio endpoint s=1/√2 or √2 gives Q=0 or Y=0, respectively, impossible at a root.

At either ray, away from the excluded ratios, g'(z) is real positive. The transverse derivative of the transformed argument with respect to the original argument is Re(z g'(z)/g(z)). It is negative for the 225° to balanced 45° correspondence and positive for the unbalanced correspondence. This computation compares the angular equations themselves around the entire root sets. In a neighborhood of each ray the new equation vanishes on the old ray and is the old equation times a continuous nonvanishing real multiplier of the computed sign, by integrating the normal derivative. Compactness and excision allow restriction to such neighborhoods. The full degree therefore changes by the product of the negative source sign and the multiplier sign. This argument does not differentiate ρ or any boundary parametrization.

The balanced 45° sector consequently has the same signed degrees as the 225° sector with t ranges interchanged. The two unbalanced sectors together have degrees 2b below and −2b above 1. Swapping an unbalanced sector to the other reverses the sign and the t range.

## 4. Why each unbalanced sector is required

The full t degree of the large-ratio sector at 45° is zero. To see this, keep the first two and angular equations fixed and add a positive constant, increasing it continuously from zero, to ρ(tY). On the finite sector boundary s=√2 one has Y=0 and this output remains strictly positive. The small-t boundary stays positive. At the large-t boundary |Q|=√2|V|−|U| ≥ |U| on this closed sector, so ρ(tQ)<0 there for T sufficiently large. Compactness now permits choosing the added constant to make the last radial residual strictly positive everywhere relevant. This proves zero total degree. On the small-ratio sector add the constant to ρ(tQ) instead. At s=1/√2 one has Q=0, and |Y|=√2|U|−|V| ≥ |V| throughout that closed sector, giving the required negative sign at T. The other boundaries are controlled as before.

There is no root at 1. Thus below and above degrees within each unbalanced sector are opposite. The swap in section 3 makes the two below degrees equal to one another, and likewise above. This proves the table.

## 5. A two-bump Jordan test showing why the table does not finish the proof

The following example has winding b=−1 on **both specified angular slices** and realizes the entire 45° table with b replaced by the slice winding. It has no t=1 solution on either slice. It has squares elsewhere, hence it refutes only the restricted argument from the two slices and the swap.

Use degrees for angles in this section. Let B₀ be the 360°-periodic triangular bump of height 1 centered at 0 and supported in [−1°,1°], affine on the two halves. For λ in [0,1.5] set

    Rλ(x) = 1 + λ [B₀(x−45°) + B₀(x−90.05°)].

The radial graph at λ=1.5 about the origin is a Jordan curve. For computing residual winding one may use the sign test Rλ(arg Z)−|Z| when |Z| ≥ 1/2. Extend continuously at 0 by replacing the test inside radius 1/2 by 1−|Z|+2|Z|(Rλ(arg Z)−1), with value 1 at 0. Interpolation with signed distance preserves each coordinate sign and zero locus. Thus at a square-free slice the winding is the same.

Write A,B,C,D for the four successive boundary radii at α, α+45°, α+90°, α+135°. Here A as a radial value is distinct from the linear map in sections 1–4. A square at a 225° base starting on ray D and ending on ray A must obey

    B = √2 A + D,                 C = A + √2 D.              (1)

All 45° squares correspond to precisely the same relations (1). Indeed for a 45° base of radii u,v, the predictions relative to its first direction e are

    Y = (√2 u−v) exp(−45° i)e,        Q = (√2 v−u) i e.

If both scalar coefficients are positive, take the base B,C. Then A=√2 B−C and D=√2 C−B, equivalent to (1). If v>√2 u take the base A,B. Then D=B−√2 A and C=√2 B−A. If u>√2 v take the base C,D. Then B=√2 C−D and A=C−√2 D. Each is equivalent to (1). Equality in a sector cutoff would put a predicted vertex at the origin.

In (1) both B and C must be at least κ=1+√2, forcing them onto the first and second bump respectively. Thus A=D=1, so B=C=κ is necessary and sufficient. With both bumps active and λ positive, B=C implies |α|=|α−0.05°| in the common angular window, hence α=0.025°. The only simultaneous solution in the entire deformation is there at λ*=√2/0.975, strictly less than 1.5. In particular no square occurs on the final two slices. At that final height the two central radii at α=0.025° both exceed κ, so the earlier four-ray inequalities also hold at this center.

For the local winding computation, take the orientation (λ,α). At the crossing the map (λ,α) to (B,C) has positive determinant, since B,C have λ derivatives 0.975 and angular derivatives −λ,+λ. The following are the two signed radial residuals in their original order (Y,Q) near the crossing, for each choice of base.

| Base | Residual pair | Jacobian determinant in (B,C) |
| --- | --- | ---: |
| D,A | (C−κ, B−κ) | −1 |
| B,C | (1−√2 B+C, 1−√2 C+B) | +1 |
| A,B | (1−B+√2, C−√2 B+1) | −1 |
| C,D | (B−√2 C+1, 1−C+√2) | −1 |

Changing from α to the starting angle of each base adds a constant and preserves orientation. The low and high λ boundaries have orientations −α and +α, respectively. The residual winding is zero at λ=0 since the two radial tests are then constant on each slice. The signed sum is −1 for the 225° slice and also −1 for the three 45° bases together. Hence both final windings are **−1**. The degree computation of section 2 applies separately with these slice windings, since for this radial graph the lifted angular change already equals the parameter gap. There is no need to deform through other angular slices. The remaining degree and swap arguments are identical.

The final graph still has a unit-circle square at 20°,110°,200°,290°, all away from the bumps. Thus even on one genuine curve, with nonzero winding of the same sign on both slices, the signed swap and all the paired scaling hits permit separation at t=1. A closing argument must use further information, for example the dependence on all angles or on all interior origins at once.

## 6. The connected motion test detects this example

At the origin take r=1. Any interior point at radius at least √5 must be in one of the two bumps, within strictly less than 0.2° of its center. Indeed the radius at 0.2° offset is only 2.2. Thus a connected set of such points stays in a single sector of angular width at most 0.4° = π/450 radians. Join two points geometrically by a radial segment and a circular arc to bound their Euclidean distance. The comparison path need not be in the domain. Its length is bounded above by

    5/2 − √5 + (5/2)π/450 < 0.282 < 1/√10.

Hence the criterion of Proof.md, section 1, forces a square. The example distinguishes the tests using **one fixed origin**. It does not satisfy the global no-square hypothesis, and the existence of a square here is elementary. PeakCheck.py verifies the rational comparisons, the four determinants and the explicit square directions. Its optional winding evaluation is an independent numerical check only.
