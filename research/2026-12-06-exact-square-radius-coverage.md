# Exact squares by winding transfer and reference-band coverage

Status: paper-level sufficient criteria, with algebraic Lean certificates in ExactSquareRadiusCoverage.lean. No general extraction or novelty claim.

## Finite pockets and local flux

For the area-preserving completion T from FluxRecurrenceAudit, if Omega is a finite Jordan pocket above a nonnegative k-Lipschitz graph on [a,b], f(a)=f(b)=0, and the complementary arc K is strictly above f with a<x<b, extend f by zero. T fixes the graph and moves interior points strictly right. T(Omega) has equal area but strictly larger horizontal first moment. Disjoint open upper arcs K,T(K) would give nested domains sharing the lower arc, with strict nesting of positive area, or identical domains. Both impossible. An intersection gives P,Q on K. Lower contacts u<v satisfy P_x=u-(f(v)-f(u)), Q_x=v-(f(v)-f(u)). If u<=a then P_x<=a; if v>=b then Q_x>=b. Thus no artificial contacts. This is a sufficient condition, not a general pocket extraction theorem.

For the proper strip of PR169, Tonelli gives integral F(t) dt = integral_Omega (T_x-x) dA, between integral_Omega H/(1+k^2) and integral_Omega H/(1-k^2). Finite integral of H precludes positive monotone F on the whole line. Finite peak comparisons imply opposite signed strip differences in two slabs; using finite artificial extensions requires separate genuine-contact localization and connected inside/outside witnesses. No unconditional finite-corridor conclusion claimed.

## Direct crossing and irregular lower arc

For a straight lower segment, T(x,y)=(x+y,y). An upper crosscut with endpoints (a,h),(b,h), interior y>h and b-a>h has alternating endpoints with its shear, so intersects it. All lower projections must lie strictly inside the genuine segment. For an arbitrary continuous lower crossing confined to |y|<=w, at a square zero Q-T(P)=(-A_y,B_y-A_y), norm <=sqrt(5)w. Homotope a straight monotone lower reference parametrization to the actual parametrization, fixing the endpoints or keeping them in padded end faces. If the endpoint clearance m between the four upper endpoint positions and opposite arcs is positive and sqrt(5)w<m, no upper boundary zeros occur. Require lower endpoints to bracket the full horizontal extent of K by >2w (both lower x coordinates differ from corresponding upper x by <=2w). Require w<h. On the full four-parameter box, straight residual degree reduces to signed planar crossing degree +/-1; homotopy preserves it. This is a paper-level degree proof, not formalized.

A general four-crosscut construction also works: exact square A=(x,y), B=(x+u,y+v), P=(x-v,y+u), Q=(x+u-v,y+u+v). Independent contact coordinates r1=A_y,r2=B_y,r3=P_y-1,r4=Q_x-1 give y=r1,v=r2-r1,u=1+r3-r1,x=r4-r3+r2. Other coordinate errors are <=3delta when |ri|<=delta. Genuine horizontal crosscuts near A,B,P and vertical crosscut near Q with transverse width <delta and longitudinal half-length >3delta supply opposite signed-distance faces in the corresponding rectangles. Miranda gives a square of side >=1-2delta. Local crosscuts must connect opposite sides and remain strictly inside the transverse faces. The same principle applies to three tangent contacts and a radial one with independent linear coordinates.

## Exact squared-radius reconstruction

Rotate around the chosen center so D=(0,-rho), rho>0. Prescribe |A|^2=m, |C|^2=n, put X=(m-n)/(2rho), Y=sqrt(m+n-rho^2-X^2), taking positive Y. Then
A=((X+Y+rho)/2,(Y-rho-X)/2),
B=(X,Y),
C=((X-Y-rho)/2,(Y-rho+X)/2).
A+C=B+D, J(A-C)=B-D. Squared radii are m, m+n-rho^2, n, rho^2. All vertices form an exact square throughout the argument.

## Three independent reference bands (new generalization)

Normalize squared radii by S>0. Let a,b,c in [.97,1.03], each with a continuous angular path confined to its squared-radius band of positive half-width e<=.001. Each path has absolute lifted angular increment >=Theta (reverse parametrization if necessary). References may coincide or be reused. Set d=a+c-b. Choose E with 3e<E<=.01 and enlarge the independent m,n half-width to e' with e<e'<=.002 and 2e'+e<E. Suppose D is a genuine continuous passage between squared radii d-E and d+E, confined to this band, with lifted angular range W.

In the normalized box m in [a-e',a+e'], n in [c-e',c+e'], rho^2 in [d-E,d+E], all four prescribed squared radii lie in [.8,1.2]. Then |X|<.25, .85<Y<1.1, .89<rho<1.1. Radicand is positive. Each A,B,C has continuous polar offset within .5 radians of its cardinal reference direction: B's tangent ratio is <.25/.85, A,C ratios are <(.25+.25)/(.85+.89-.25). Both <.5, so the angle itself is <.5. The side length is (sqrt((Y+rho)^2+X^2))/sqrt(2)>1.2 in normalized units.

The m,n faces have strict opposite signs in the squared-radius residuals for A,C. At rho^2=d-E the B squared radius is >=b+E-2e'>b+e, and at d+E it is <=b-E+2e'<b-e. Choose three independent path parameters; each angle residual has strict opposite endpoint signs whenever Theta>W+2pi+1: target angular range has width <=W+1, and a multiple of 2pi can fit inside a reference angle interval with the stated extra length. The six-dimensional Miranda theorem now gives four exact contacts on the original paths. No monotonicity or rectifiability needed. Thus square-freeness forces W>=Theta-(2pi+1). The extremal-angle subarc of D is itself a reference path in the new band with absolute angular increment W. Physical square side >1.2 sqrt(S).

The previous two-reference recurrence is the special case a=c=q^2/S, b=p^2/S. With distinct widths the sharp radial-face requirement is E>e_a+e_b+e_c; angular and positivity margins still need checking. For the two-reference recurrence E>2e_q+e_p, the limiting positive characteristic root is 1+sqrt(2). Width growth cannot be ignored.

## Reference grid expansion and confinement (new)

If reference centers contain the finite arithmetic grid s+jg, j=0,...,N, then sums a+c-b cover the enlarged grid s+jg, j=-N,...,2N. For j<0 use a=c=s, b=s-jg; for 0<=j<=N use a=s+jg,c=b=s; for j>N use a=s+Ng,c=s+(j-N)g,b=s. All reference centers must meet the narrow-window condition above. If the curve's radial image contains each full target band, continuity yields a genuine passage for each one: use last hit of the lower endpoint before first hit of the upper endpoint (or reverse). A square-free curve then has reference paths at every target center with half-width E and winding >=Theta-(2pi+1).

More strongly every passage through any target band has angular range at least Theta-(2pi+1). A subarc with smaller angular range therefore cannot cross any full target band. If its radial range [lo,hi] is in a region covered by consecutive target centers with spacing g, and [lo+E,hi-E] contains a target center whenever hi-lo>2E+g (e.g. lo+E and hi-E within the grid's endpoint range), then hi-lo<=2E+g. Proof: choose a center d in [lo+E,lo+E+g]; if hi-lo>2E+g the subarc contains a genuine passage through [d-E,d+E], contradiction. This is a square-free concentration theorem conditional on a reference grid, with no finite radial variation required.

Iterating reference-grid expansion triples the index span per step (where every target band is traversed and all hypotheses remain valid); winding loses at most C=2pi+1 per step, widths multiply by slightly more than three. Relative thickness may stay comparable to grid span with summable strict margins, but absolute widths grow. This is not a proof that arbitrary nested winding produces a starting grid, nor a global contradiction.

## Concentration obstruction and finite variation

The monotone-radius spiral sqrt(S-E+2Et) exp(2pi i Nt), 0<=t<=1, is injective and winds N times. A subarc confined to squared-radius half-width e<E has angular increment at most 2pi N e/E. Thus bounded-loss thinning cannot follow from injectivity alone. This example is not claimed square-free.

If squared radius has total variation V, partition at successive first exits by distance e from starting radius; at most floor(V/e)+1 pieces, each in a band of half-width e. Their signed angular increments telescope, so at least one has absolute increment >=|Theta|/(floor(V/e)+1). No general finite-variation assumption is available.

An angular subarc with increment H and range H exists by taking first hit of the target lifted angle and last hit of the starting angle. Either its radial range <=2e or it contains a full radial passage of squared-radius half-width e with angular range <=H. Its center is not freely chosen. Reference coverage above is one way to prohibit the second alternative, conditional on the grid.

## Remaining gap

Extract a sufficiently dense, strongly wound reference grid or an equivalent radial barrier coverage directly from the general winding obstruction, or find an alternative contradiction. Neither Jordan injectivity nor finite area alone supplies such a grid. The general conjecture is not proved. All topological arguments here remain paper-level; Lean certifies the stated scalar identities and inequalities only.
