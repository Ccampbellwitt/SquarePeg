# Square Peg Conjecture — Round 180
## An asymmetric closure with a complete macroscopic square census

**Date:** 16 October 2026. **Status:** An exact rational result for one explicit nested-fold Jordan family, verified by two independent finite-algebra tests. It does not solve the unrestricted Square Peg Conjecture.

### Motivation

Round 179 found that the rectangular closure of the nested-module construction carried a continuous family of macroscopic inscribed squares, so the model could not test whether all squares of a hypothetical square-free limit disappear to zero side length. Here we replace the outer rectangle by an asymmetric polygon and obtain a *complete square count above the fixed cutoff 1*, for every finite truncation and the infinite limit.

### The curve

The positively oriented outer heptagon has vertices

```
(0,0), (5,0), (29/5,11/10), (111/20,19/5),
(16/5,87/20), (7/10,393/100), (-9/20,9/5).
```

Replace disjoint subintervals of its bottom edge with the 48-node two-fold module M from Round 178. Module n, n>=3, has center `x_n=2/5+2^(-n)` and scale `sigma_n=4^(-n)`; the module endpoints are located at `x_n - (1037/800)sigma_n` and `x_n+(237/400)sigma_n`. The rest of the lower edge stays horizontal. The gaps between adjacent supports are positive:

`2^(-n-1)-(2311/1600)4^(-n)>0` for every n>=3.

The copies shrink to `(2/5,0)` and are mutually embedded. The rest of the heptagon lies outside the modified bottom strip. Consequently, their infinite concatenation makes a Jordan curve. The finite straight-spine polygons for 0, 1, 2, 3 and 4 modules were independently verified simple using exact rational nonadjacent-edge intersection tests. The optionally smooth connector changes from Round 178 are supported inside the same narrow rectangular region and do not affect the theorem below.

All modified lower-boundary points lie inside

`R=[0,3/5]×[-1/25,1/25]`.

Its diameter is `sqrt((3/5)^2+(2/25)^2)=sqrt(229)/25<1`. (For the support actually used the box is quite conservative.) Thus **any square of side at least 1 has at most one vertex in R**.

### Exact transverse outer square

Let `x=46327/51860` and `s=102747/25930`. The four vertices

```
P0=(x,0), P1=(x+s,0), P2=(x+s,s), P3=(x,s)
```

lie in strict interiors of the heptagon edges 0,0,3,4 respectively. Their associated edge parameters are

`u0=46327/259300, u1=251821/259300, u2=766/2593, u3=4785/5186`.

The four-coordinate square-equation map is

`H=(P2-P1-J(P1-P0), P3-P0-J(P1-P0)), J(x,y)=(-y,x)`.

Its edge-parameter Jacobian determinant is exactly `-2593/40=-64.825` at this square. The square is transverse, positive-sized (`s≈3.96247589664`) and unchanged by insertion of any number of local modules, since its supporting points lie away from the modification region. This proves one macroscopic square survives in every truncation and the infinite limit.

### Why there is exactly one square of side >=1

We establish *both* exclusions rigorously:

**(i) Squares with zero vertices in R.** Such a square has all four vertices on seven fixed exterior edges: the bottom line segment (contained in the original heptagon's bottom edge) and the six unchanged outer heptagon edges. Complete rational enumeration of the base heptagon's 7^4=2401 ordered edge assignments gives **exactly one nondegenerate square**, the transverse one above. Seven consistent rank-deficient assignments have all four vertices constrained to the same supporting line, hence cannot produce a nondegenerate square. No exterior-edge square of side >=1 other than the exhibited square exists.

**(ii) Squares with exactly one vertex in R.** Enlarge the available exterior bottom segment to `[1/2,5]×{0}`, which can only add hypothetical candidates. Keep the six other unchanged heptagon edges. For each choice of which of the four cyclically ordered square vertices lies inside R (4 choices) and assignments of the other three to the exterior edges (7^3 choices), solve the three supporting-line constraints in the square's four geometric parameters `(X,Y,U,V)`, where

```
P0=(X,Y), P1=(X+U,Y+V),
P2=(X+U−V,Y+U+V), P3=(X−V,Y+U).
```

Every one of the `4*7^3=1372` exact linear systems has rank 3. Parameterize its solutions by one free rational parameter `t` and impose exact interval constraints for the three exterior line segments plus the near-vertex rectangular box. The auditable `exact_box_audit.py` uses only rational arithmetic (SymPy Rational), not floating point, for this calculation. Exactly **eight** assignments have feasible intervals, and each forces `U=V=0` (all four supposed vertices coincide). The eight cases have all three exterior vertices on the same bottom edge or on the leftmost side at `(0,0)`; their exact constraints are recorded in `exact_box_certificate.json`. Thus **no nondegenerate square of any size** can have exactly one vertex in R and the other three on these outer edges.

Finally, a square of side >=1 cannot have two vertices in R, since their separation is at least the side length while `diam(R)<1`. Combining (i) and (ii) proves the following.

**Theorem (specific family).** *For every finite number of inserted modules and for their infinite Jordan-curve limit, there exists exactly one geometric inscribed square of side length at least 1. Its side length is the constant `102747/25930`. The same holds after any changes of the local modules that stay within R, retain the embedded Jordan property, and do not alter the seven fixed exterior carrier edges.*

This is an exact all-scale statement for the specified geometry. It is not a universal square-peg theorem.

### Independent numerical/finite checks

The `round180.py` algorithm reproduces the complete rational **macroscopic** enumeration for zero through four inserted modules (7 to 199 edges). It explicitly handles rank-deficient support systems: all feasible ones have all four supports collinear. Results:

| Number of inserted modules | Polygon edges | Geometric squares with side >=1 |
|---:|---:|---:|
| 0 | 7 | 1 |
| 1 | 55 | 1 |
| 2 | 103 | 1 |
| 3 | 151 | 1 |
| 4 | 199 | 1 |

These finite counts are a cross-check, not the basis for the all-scale theorem. The exact box audit and heptagon enumeration are the proof of the all-scale claim.

### Parity interpretation

There is exactly one macroscopic square above the cutoff 1; its vertex order follows the counterclockwise boundary (type I). The infinitely many other *known* square configurations from the modules have side less than 1, and the complete small-square count has not been determined. Consequently the fixed positive cutoff carries a stable odd geometric-square parity in this family. **The example is inherently unsuitable for testing disappearance of every positive-size square**: its outer boundary provides an explicit witness at every scale. A different global family must remove such rigid square witnesses if the goal is to study all-parity escape into the configuration-space diagonal.

### Limitations and next experiment

The all-scale theorem is specific to the retained exterior heptagon and the fixed small box. It does not claim that every heptagonal closure has such a persistent square, nor does it provide a new existence theorem for arbitrary Jordan curves. For further research, deform the **outer closure as a parameter varies**, while preventing known macro witnesses from being artificially preserved, and follow all square configurations above a fixed cutoff. A useful controlled test would vary the outer edges until the transverse macroscopic square reaches a genuine bifurcation, then determine whether another square survives elsewhere. This brings the experiment closer to studying diagonal escape instead of merely retaining a square by construction.

**Literature context:** Gregory Chambers, *On the Square Peg Problem*, Discrete & Computational Geometry (2025), proved existence for curves suitably near a smooth Jordan curve. The full conjecture for arbitrary Jordan curves remains open as of the cited 2026 status record.

### Files and reproduction

- `round180.py`: exact nested geometry and finite rational edge enumeration, 0–4 modules.
- `exact_box_audit.py`: complete **rational** 1372-assignment proof; produces `exact_box_certificate.json`.
- `macroscopic_census.csv` and `.json`: complete finite counts and rank-deficient diagnostics.
- `plot180.py` and `round180_geometry.png`: main and zoomed geometric figure.