# Square-free affine squared-radius spirals and the limits of winding concentration

## 1. Exact square exclusion on an open arc

Let I be a real angular interval and let rho(theta)=sqrt(a+b*theta)>0 on I, where b is a nonzero real constant. Then the single branch gamma(theta)=rho(theta)*exp(i theta) is embedded (strict radial injectivity) and contains no nondegenerate square.

Proof. Suppose P,Q,R,S are square vertices in geometric counterclockwise order. Opposite squared radii balance about the polar origin:
 |P|²+|R|²=|Q|²+|S|².
Writing theta_P,...,theta_S for their actual lifted angular parameters in I, the affine squared-radius identity and b!=0 imply theta_P+theta_R=theta_Q+theta_S. Thus the two nonzero complex products PR and QS have equal phases, so the determinant of their real-imaginary coordinate vectors vanishes.

Write P=C+v, R=C-v, Q=C+iv, S=C-iv, v!=0. Then PR=C²-v² and QS=C²+v². If C=x+iy and v=u+iw, the determinant just mentioned is
 4*(x*u+y*w)*(x*w-y*u).
Its vanishing forces C dot v=0 or C cross v=0. In the first case |P|²=|R|²; in the second |Q|²=|S|². Either equality contradicts strict radial injectivity on the single spiral branch. This proof does not depend on angular ordering, winding count, or near-circular assumptions. In particular it applies to every finite subarc of the positive-radius Fermat/parabolic spiral, and to either sign of its squared-radius pitch. It does not assert the same conclusion for the two-branch union.

The conclusion is an elementary paper proof, not a claim of priority. Standard terminology: https://mathworld.wolfram.com/FermatsSpiral.html. Related informal research on different monotone spirals with infinite swept area appears at https://tangled.org/zzstoatzz.io/notes/blob/bd1daa7761bbe44c52cf2f8f7cc8791106227dbd/math/geometry/squares-at-a-spiral-point.md (not used as a theorem here).

## 2. Concentrated winding of fixed positive signed area without squares

For each positive integer N define a smooth embedded arc with theta in [0,2*pi*N] by
 rho_N(theta)² = 1/N + 3*theta/(2*pi*N²).
The endpoint radii are 1/sqrt(N) and 2/sqrt(N). The image is in the disk of radius 2/sqrt(N), so its diameter d_N <=4/sqrt(N) tends to zero. Its radial closing chord avoids the origin and contributes zero to the polar signed-area integral. The closed path has winding N about the origin, and its signed winding area equals
 (1/2)*integral_0^(2*pi*N) rho_N(theta)² dtheta = 5*pi/2.
Nevertheless every individual open arc is square-free by Section 1. One can make the arcs uniformly as close to a circle *in relative radial error* as desired: replace the outer radius by (1+eta_N)/sqrt(N) for any eta_N>0 tending to zero, and interpolate the squared radii affinely in theta. The same exclusion proof applies and the signed area equals pi*(1+(1+eta_N)²)/2 >=pi. The winding number remains N and diameter tends to zero.

Thus even arbitrarily many coherent complete turns, arbitrarily thin near-circular annuli, and nonvanishing concentrated signed winding area together do not force a square on a finite smooth embedded open arc. This refutes the proposed local implication from the geometric concentration estimates of PRs 76–78 alone. A square on the closed path obtained by adding the radial chord, if supplied by the annular theorem, must use that artificial chord.

## 3. The unresolved global implication

The arcs above vary with N and have no common nondegenerate limiting curve. They are NOT a counterexample to the Square Peg Conjecture, nor to a theorem about a single fixed embedded spiral with infinitely many turns and divergent swept area. A single affine squared-radius branch tending toward radius zero has only a finite angular span for fixed nonzero pitch; allowing the pitch to vary between scales is precisely a new issue. The example also does not construct a square-free Jordan curve or show that all smooth approximations of any fixed Jordan curve have this affine structure.

Hence the necessary winding-concentration condition for hypothetical square-free Jordan curves remains valid, but we must not try to close the proof by an implication depending only on the data of one concentration arc. Further information is needed about the compatibility of winding across scales in a fixed original curve, or about interaction of the two sides of the Jordan curve and its global index. A proposed next research direction is to distinguish affine squared-radius drift (which obstructs open-arc squares) from nonlinear changes in drift across successive turns, and then seek a robust sign or degree mechanism using those changes. This is a research target, not an established implication.

Lean additions certify the real polynomial phase factor, equal-radius consequence, affine angle-balance implication, and constant-area arithmetic. The complex polar interpretation, winding integral calculation and geometric theorem remain paper-level. No new conjecture solution or literature novelty claim.
