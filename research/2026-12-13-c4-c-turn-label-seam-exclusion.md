# C4-C: Turn-label exclusion of double seam escape

2026-12-13. C4 and ROOT OPEN. Paper-level result on the original curve, independent of the inverse-continuity rate. Preserve C4-A and C4-B. The previous two-route metric test is retained as an independent sufficient test.

## 1. Short crosscut extraction from a double visit

Let Γ be a Jordan curve, P and B_* distinct genuine points, and Γ_+, Γ_- the two closed boundary arcs between them, both oriented from P to B_*. Let T be a closed disk disjoint from P and B_* that meets both arcs. Then T contains a nondegenerate straight crosscut β with endpoints x_+ on Γ_+ and x_- on Γ_- and open interior disjoint from Γ.

Proof. Choose y_+ and y_- in the respective intersections with T. They are distinct because the arcs share only the two anchors. The segment from y_+ to y_- is in T. Along its affine parameter choose the first visit to Γ_-; then the last preceding visit to Γ_+. Both exist by compactness, and are strictly separated since the segment avoids the anchors. The intervening open segment meets neither arc, hence misses Γ. This is β. Its open interior is entirely in one complementary domain by connectedness. The endpoints need not be the initial chosen visits. Length β <= diam(T). The crosscut together with either of the two original arcs between its endpoints is a Jordan loop, by injectivity and interior disjointness.

Apply to the original anchored sweeps of the previous note. A minor qualification is essential: the truncated sweeps omit initial neighborhoods of P. To conclude the newly selected endpoints are in those sweeps, choose the protected start cutoff ell0 < dist(P,T), in addition to the previous strict cutoff bounds. The last-exit trimming could still omit earlier visits to T before the last small-radius return; therefore use the following precise alternative. Define visit labels on the FULL two parameter arcs. If both truncated sweeps visit T, the crosscut endpoints are visits on the full arcs, not necessarily the truncated sweeps. No claim that they lie after the last exit. A condition on ALL full-arc visits suffices to prohibit double visits by the truncated sweeps. Alternatively, use the initial segment construction and explicitly verify that no omitted points of Γ meet T. The distinction must not be suppressed.

## 2. Exact integer turn-label constraint

Fix q off Γ and outside T. Since T is a convex disk not containing q, it has a continuous real argument φ(z) of z-q with angular range strictly less than π. Choose real continuous angular lifts α_+, α_- along the full two arcs from P to B_*, initialized at the SAME real angle of P-q. For any visit x on its respective arc in T, define the integer
  k_±(x) = (α_±(x)-φ(x))/(2π).
Let S_±(T) be the sets of these integers. They are finite on any fixed full parameter arc and compact T, because the lifts are bounded and φ is bounded. They may contain many different turns.

If both visit sets are nonempty, extract the crosscut above. Traverse P to x_+ along Γ_+, follow β from x_+ to x_-, then traverse Γ_- backwards to P. This is a simple Jordan loop: the two boundary subarcs are disjoint except at P, and the open crosscut misses Γ. Its winding about q is 0 or ±1. The change of argument along β equals φ(x_-)-φ(x_+), since β is contained in T. Summing the three angular increments gives exactly
  ind(loop,q) = k_+(x_+)-k_-(x_-).
Consequently
  both S_± nonempty => exists k_+ in S_+, k_- in S_- with |k_+-k_-|<=1.
This is an exact obstruction, independent of δ, b_j, μ or length of Γ. Its contrapositive states that if all cross-route pairs of visit integers have distance >=2, then at least one full arc misses T. If either set is empty, that conclusion already holds. The integer labels are independent of the choice of φ up to common translation; common initial angle is essential.

In particular, it is NOT sufficient to exhibit one pair of distant turn labels. There may be other visits in different turns with small label difference. The proof produces a compatible pair, not a bound on every pair.

## 3. Application to the actual seam disks

For the trapped anchor P and seam disk E=closed B(q,δ), the enlarged seam E'=closed B(q,sqrt(2)δ) has B-preimages T_C,T_D centered at q±J(P-q), radius 2δ. If r=|P-q|>3δ and B_* is as remote as in the anchored sweep, both disks avoid q and both anchors. Compute the integer sets for these disks along the two full arcs, using the actual angular lifts about the same q from the winding extraction (q off Γ). For each label, either:
- one route misses its target disk, so its positive-cutoff completion sweep makes N genuine cap contacts; or
- there are compatible visit integers within one turn, and an actual straight crosscut of length <=4δ in that target disk separating P from B_* in the circular order.

Thus an established turn-label gap for each target gives at least 2N distinct anchored exact triples under square-freeness, just as the earlier inverse-profile test did, but without requiring 4δ<b_j. These routes may split between labels. This does not prove the gap from the existing high net winding: multiple returns can occur at the same turn label. The finite grid masks and first/last visit order of PR214 do not yet bound ALL full-arc target labels.

## 4. Two escape crosscuts impose an ordering constraint

If both labels double-visit, extract one crosscut in each of the two disjoint target disks. Each joins the two full arcs, avoiding the anchors. If the two open crosscuts are in the same complementary domain, their endpoints cannot alternate on Γ. Indeed in the Jordan disk model of that domain (for the exterior use the one-point compactification), a proper simple crosscut separates the two boundary arcs between its endpoints, so any other crosscut with alternating endpoints must intersect it. The extracted crosscuts are disjoint by disjoint target disks. Equivalently the order of the selected C/D crosscut endpoints from P toward B_* on Γ_+ must match their order from P toward B_* on Γ_- if both crosscuts lie on the same side. Opposite order forces the crosscuts into opposite complementary domains. No order for every raw visit is asserted.

The selected Jordan loop in section 2 also has index of magnitude <=1 at every center outside Γ and T, not just q. On centers outside T the straight closing chord of its genuine P-side boundary arc is exactly β, so its chord-closed index has this bound directly. In particular, no such crosscut can cut off a genuine P-side arc with high chord-closed winding. To contradict double escape using C4-A, one must force that actual P-side arc to retain the large winding, or establish the all-visit turn-label separation. A short crosscut by itself does not rule out cancellation by additional genuine subarcs.

## 5. Next target and verification

The seam branch now has two independent exclusion tests: the inverse-profile comparison, or the all-visit integer gap. The latter is a qualitative winding restriction on actual points of the original curve and avoids arbitrary modulus rates. The nested-cap passage hypotheses supply high winding and matched orders for selected passages, but not yet the needed gap on the entire anchored arcs. Seek to constrain visits using the two trapped components and actual short conformal crosscuts, preserving the possibility of compatible low-turn returns until ruled out. No universal seam exclusion, dense-contact exclusion, or square proof claimed. Elementary integer gap implication can be formalized; crosscut extraction and Jordan index theorem remain paper-level. C4 and ROOT OPEN.
