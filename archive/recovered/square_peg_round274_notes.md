# Square Peg Research — Rounds 274–277

**Scope:** Explicit double spiral only. Does not solve the unrestricted Square Peg Conjecture or certify a complete count of squares near the singularity.

## The curve

Let `r(t)=1/log(e+t)` and `q(t)=[r(t)+r(t+2π)]/2`, `t≥0`. Take the inward strand `A(t)=r(t)e^{it}`, return outward along `B(t)=q(t)e^{it}`, and join the outer endpoints by a radial segment. The resulting boundary is a Jordan curve.

## Strand-type classification

Cyclically ordered type-I square vertices on the two spiral strands occur in the possible patterns `AAAA`, `AAAB`, `AABB`, `ABBB`, `BBBB`. The first and last are impossible because the squared-radius equality `|z0|²+|z2|²=|z1|²+|z3|²` contradicts strictly monotone radius along four successive vertices of a single strand.

All three remaining patterns are represented by interval-Newton-certified roots of the four real square residuals `z2-z1=i(z1-z0)`, `z3-z0=i(z1-z0)`. A runnable verifier is `square_peg_round274_classification.py`, with sample roots for each family. Numerical exploration did not attempt exhaustive classification. Raw Jacobian signs depend on parameter conventions and are not a parity invariant by themselves.

Necessary radial restrictions from the same squared-radius identity:

- `AAAB` (A inward): `r(t2)<q(t3)<r(t0)`.
- `AABB`: `r(t0)²-r(t1)²=q(t3)²-q(t2)²`.
- `ABBB` (B outward): `q(t1)<r(t0)<q(t3)`.

## No small square can have the origin as a vertex

Set `g(t)=-r'(t)=1/((e+t)log(e+t)²)`. It decreases in `t`. For `u≥20` one has

`g(u)/g(u+2π)<3`.

Indeed, writing `x=e+u`,

`g(u)/g(u+2π)=(1+2π/x) [1+log(1+2π/x)/log(x)]²`,

whose factors are decreasing and whose value at `u=20` is less than 1.49.

Now

`r(u)-r(u+π/2)=∫_0^{π/2}g(u+x)dx ≤(π/2)g(u)`,

`r(u+π/2)-r(u+2π)=∫_{π/2}^{2π}g(u+x)dx ≥(3π/2)g(u+2π)`.

Thus `q(u)<r(u+π/2)`. Also strict convexity of `r` gives `q(u)>r(u+π)>r(u+3π/2)`. Therefore if `r(t)=q(u)` with `u≥20`, monotonicity gives

`π/2 < t-u < 3π/2`.

An inscribed square having the origin as a vertex requires two other adjacent boundary vertices of equal radius and exactly perpendicular angular separation. Equal-radius pairs cannot lie on one strand because its radius is strictly monotonic. For an A/B pair in the tip neighborhood `|z|<q(20)≈0.30857862`, the difference in arguments is strictly between `π/2` and `3π/2`, and therefore is not perpendicular. Contradiction.

**Conclusion:** No nondegenerate inscribed square whose four vertices lie in `B(0,q(20))` has any vertex equal to the origin. Consequently, along a continuous path of inscribed squares confined to this punctured neighborhood, each vertex retains its strand assignment. Strand patterns can communicate only by passing out of this local region or via degenerate-limit phenomena as the neighborhood shrinks.

## Unresolved

The samples are not an exhaustive local parity count. To define a local mod-2 invariant, one must account for all types and for squares crossing both spatial and side-length cutoffs. There is no proof that these flux terms vanish for the double spiral, much less for arbitrary Jordan curves.