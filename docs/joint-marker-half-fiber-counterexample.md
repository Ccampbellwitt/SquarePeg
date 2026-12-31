# Exact joint split half-fiber does not inherit one-r-label parity

Paper geometry plus executed interval certificate. Counterexample to a pointwise refined angular-fiber inference, not to the unrestricted conjecture.

Take Y=(0,0), Z=(1,0), X=(0,1), W=(1,1), P=(.7,1), initially convex polygon in positive order P,X,Y,Z. P belongs to predicted side XW and uniquely maximizes L=x+y. All decimal shape constants in the executable certificate are exact binary64 numbers represented by their literals, with ample strict geometric margins.

For each of the following ellipses use normalized affine principal-axis coordinates (u,v), rho=hypot(u,v). Apply identity if rho<=1 or rho>=1.3; otherwise rotate normalized coordinates by angle 2*pi*(1.3-rho)/(1.3-1), then transform back. This is an orientation-preserving homeomorphism, identical on both end regions. Apply three positive one-turn twists in succession:
- B, pair YZ: center (.5,0), angle 0, semiaxes (.62,.35).
- C, pair XZ: center (.5,.5), angle -pi/4, semiaxes (.8,.35).
- A, pair XY: center (0,.5), angle pi/2, semiaxes (.62,.35).

Every inner ellipse contains exactly its named two marked vertices; the other true mark and P are strictly outside its outer ellipse. A/B outer ellipses have L<=.5+1.3 sqrt(.62²+.35²)<1.5; C has L<=1+1.3*.35*sqrt(2)<1.65. Thus all twists are supported strictly below L(P)=1.7, fixing all four marks and preserving P as unique support. The resulting curve is Jordan and W exterior to its hull (L(W)=2).

**Exact marked windings, without numerical integration.** Each twist changes the winding of a chord-closed arc at an inner observer by +1 for endpoint entry from outer region, -1 for endpoint exit, zero if both endpoints on same side. This follows from the lifted twist-angle endpoint formula about ellipse center; the before/after path difference cycle is supported outside the pointwise fixed inner region, so its index is constant throughout that inner region. At an outer observer the difference index is zero because supported inside the outer ellipse. Straight closing chords are unchanged since endpoints fixed. This formula holds irrespective intermediate crossings and applies additively under composition.

For (n_X,n_Y,n_Z) the three changes are B:(0,-1,+1), C:(+1,0,-1), A:(-1,+1,0). Initially zero, hence final n=0. Actual r_P=wind(Z->P+PZ;Y) changes -1 under B, zero under C and A, giving r_P=-1. P supports so alpha_P=beta_P=0; genuine split identities give p_P=+1,a_P=-1,b_P=+1. q=0 since W outside H.

**Executed complete interval certificate.** Standalone [ES2020 interval certificate](../tests/joint_marker_half_fiber_certificate.js) (blob 06abd8fe12acfba17e14f99cb37f8dbc50d78333). Executed in JS tool environment (only final console.log replaced by text output); all assertions passed. It intervals ALL positive-ray hits on all four transformed polygon edges.

For each edge parameter f=y-x, positive diagonal zeros have x>0. Propagate intervals for f and derivative through all twist maps, using IEEE binary64 nextafter outward arithmetic on every basic operation. sqrt bounds checked by outward squared intervals; pi and sqrt(1/2) have enclosing constants. sin/cos use point Taylor degree 80/81 with exact integer check 7^82*10^40<82!, then Lipschitz interval-radius enlargement or trivial [-1,1]. At twist transition intervals hull both applicable derivative bounds. Maps Lipschitz and piecewise differentiable, so a strict derivative sign proves monotonicity across branch walls. Recursive dyadic subdivision discards intervals only for verified nonzero f sign, negative x, or strict monotonicity with endpoint signs excluding a root (Y endpoint is known fixed). Certified roots have x>0, nonzero derivative sign, strict opposite endpoint signs, width <1e-11. No unresolved intervals.

| arc | intervals tested | all positive ray hits |
|---|---:|---:|
| X→Y | 4785 | 15 |
| Y→Z | 761 | 5 |
| Z→P | 5119 | 14 |
| P→X | 685 | 5 |

For C=Z→P→X start angular lift Theta(Z)=0, sheet floor((Theta-pi/4)/(2pi))=-1. Each increasing positive-ray crossing is level sheet+1 then increments sheet; decreasing is level sheet then decrements. Certified sheet at P=-1 (arg P>pi/4), at X=0 (arg X=pi/2), checking r_P and n_Y. For each C hit T, alpha=wind(X→Y+YX;T), beta=wind(Y→Z+ZY;T) equal the signed sums of leg ray crossings radially BEYOND T (closing chords miss outward ray). All radial enclosure comparisons strictly separated. Thus no approximate angle integration used for the labels.

Exact level r=-1 complete refined half-fiber table:
| half | (alpha,beta) | signed degree |
|---|---|---:|
| Z→P | (0,0) | -1 |
| Z→P | (0,1) | +1 |
| Z→P | (-1,1) | -1 |
| Z→P | (-1,0) | +1 |
| P→X | (-1,0) | -1 |
| P→X | (-1,1) | +1 |

All omitted classes zero. Approximate display of the six r=-1 roots (script emits full validated intervals):
| half | edge parameter | radial x=y | (alpha,beta) | sign |
|---|---:|---:|---|---:|
| ZP | .37661209121 | .4443317 | (0,0) | - |
| ZP | .37832065296 | .7819738 | (0,1) | + |
| ZP | .38952949088 | .4540673 | (-1,1) | - |
| ZP | .80589289793 | .4456063 | (-1,0) | + |
| PX | .23594993347 | .4454633 | (-1,0) | - |
| PX | .36459905775 | .7533941 | (-1,1) | + |

Thus complete r=-1 mass zero on BOTH halves, as required on XW side with negative r. But exact joint alpha=beta=0 class has -1 (ODD) on Z→P and zero on P→X. At that strict open diagonal mark M, n=q=0 and p=+1,a=-1,b=+1 by the genuine split sums; all true X,Y,Z wide by these labels. P off diagonal has the same genuine split labels. The other actual split classes really compensate. Both inheritance of r-only parity and equality of the two joint half parities are false pointwise, even with embedded arcs and unique support.

This is an interval-validated calculation, not CI or Lean verification. No global odd original marked charge, shared interior incidence carrier or square-free curve asserted. A genuinely global original joint-degree relation remains necessary.

## Independent audit and stronger remote-support version

Erdős independently checked outward interval operations, derivative hulls at twist transition walls, exhaustive root isolation, sheet count and outward-ray split signs. The Taylor integer bound can even be strengthened to 7^82*10^41<82!, giving ample rounding margin for the tail constant. The pointwise obstruction survives the stronger requirement that P is outside ALL closed true cells. In coordinates L=x+y,T=y-x, the twists are supported in L<1.65. Cut the unchanged cap of the original polygon at L=1.68 (on ZP, T=0.262857...; on PX, T=0.32). Replace the cap along its original cyclic order by the simple piecewise linear path through B'=(1.69999,0.28), P=(1.7,0.3), A'=(1.69999,0.32), joining the cut endpoints. These numbers in this paragraph describe (L,T). The cap is monotone in T and does not meet T=0; the outside rest has L<=1.68. Direct vertex comparisons show B' uniquely maximizes L-0.001T and A' uniquely maximizes L+0.001T (the unchanged rest has |T|<3). P still uniquely maximizes L. All three supports are on the opposite arc, with B' and A' separating P from the true cells. The cap change occurs in a contractible region separated from the true observer marks and closing chords and misses the diagonal ray; hence the same split labels and all certified ray hits are retained. This is a paper modification of the already interval-certified curve, not another CI run. No global odd selection is asserted.
