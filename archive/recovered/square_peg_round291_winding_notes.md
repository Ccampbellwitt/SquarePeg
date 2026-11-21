# Square Peg research — Round 291–292: certified local two-variable degrees

**Scope and limitations.** This note concerns the explicit two-strand Jordan spiral

\[
A(t)=r(t)e^{it},\quad B(u)=q(u)e^{iu},\quad
r(t)=\frac1{\log(e+t)},\quad q(u)=\frac{r(u)+r(u+2\pi)}2.
\]

It is **not** a proof of the unrestricted Square Peg Conjecture, not a classification of all spiral squares, and not a determination of a local singularity parity. The computed winding is an interval-arithmetic certificate conditional on correct execution of the accompanying program and its numerical libraries.

## Two-point square map

For a point `a=A(t)` on strand A and a point `b=B(u)` on strand B, put `w=b-a`, `c=b+iw`, `d=a+iw`. All four points form a geometric square with positively oriented vertices `(a,b,c,d)`, and `G(t,u)=(f(c),f(d))=0` precisely when the two completed corners lie on the Jordan curve. For mixed-strand *type-I* inscribed squares, using the unique boundary-ordered A-to-B pair counts the geometric square once. However, **zeros of G need not all be order-preserving**, so a global degree cannot automatically be equated with type-I parity.

For `0<|z|<q(0)`, put `T_A(|z|)=exp(1/|z|)-e`, and let `T_B(|z|)` denote the unique nonnegative solution of `q(T_B)=|z|`. An analytic defining function vanishing exactly on the two spiral strands in this punctured disk is

\[
f(z)=\cos\frac{T_A-T_B}{2}-\frac{\Re z\cos\frac{T_A+T_B}{2}+\Im z\sin\frac{T_A+T_B}{2}}{|z|}.
\]

Its values are continuous on this punctured domain and its zeros are the spiral boundary. We calculate Brouwer degree on a compact rectangle only after also verifying that the completed corner points remain in this domain throughout its **interior**.

## Certified winding method

The boundary of each rectangle is split into intervals. For each parameter interval, outward-rounded interval arithmetic bounds the two coordinates of `G` over the entire interval. The inverse `q^{-1}` is bounded using numerical bracketing *followed by independently checked interval inequalities* `q(t_left)>max radius` and `q(t_right)<min radius`. A segment is only accepted if the resulting `G` interval rectangle excludes `(0,0)`. Otherwise it is subdivided. Because the interval image rectangle is convex and avoids the origin, its image arc can be homotoped to the chord joining its endpoint images without changing winding. The chords form a closed polygon whose winding is computed from phase increments, all well below `pi`.

The rectangle interiors also pass interval-domain checks. Thus the calculated integer is the Brouwer degree of `G` in that box, so it guarantees **at least one zero**; it does not by itself guarantee only one zero.

## Results

| Strand pattern of previously isolated type-I root | A parameter center | B parameter center | Parameter halfwidth | Certified degree | Accepted boundary intervals | Adaptive subdivisions |
|---|---:|---:|---:|---:|---:|---:|
| `AAAB` | 20.176673234765 | 9.574790957333 | 0.01 | +1 | 138 | 10 |
| `AABB` | 27.438856003134 | 29.246120210218 | 0.10 | +1 | 169 | 41 |
| `ABBB` | 16.492991349407 | 24.474484331056 | 0.01 | −1 | 148 | 20 |

The sum of the degrees of these **three disjoint boxes** is `+1`. This is not the degree of all the zeros near the singularity, nor the complete parity at a spatial/side-length cutoff. More roots, including non-order-preserving solutions of the two-point map, may be present elsewhere.

## Remaining goals

1. Find a larger parameter region around several different root families such that the defining function and domain of the map are verified everywhere, and certify its full boundary winding. Naive boundary sampling has been unstable and a large interval rectangle may require substantial subdivision.
2. Isolate and exclude non-order-preserving zeros if interpreting the global degree as the parity of type-I geometric squares.
3. Derive explicit flux formulas for the inner and outer boundary as spatial and side-length cutoffs tend to zero. **No approximation-independent local parity charge has been established.**

### Reproduce

Run `python square_peg_round291_certified_winding.py` (requires Python, SciPy, mpmath). The program prints the per-box degrees and verifies both the interior domain checks and interval winding conditions.