# Simultaneous exact opposite-aspect rectangle sweep with a common diagonal

Paper countermodel to a common-support/common-diagonal connectivity-only approach. Both rectangle aspect sectors can occur in continuous, strictly positive families on the SAME Jordan curve, have exactly the SAME old split labels, share two actual vertices at every row, and sweep every exposed support outside one fixed maximal detour. This does **not** realize odd complete fixed-P rectangle row degrees and is not a square-free example.

## Exact base shapes

Use complex coordinates, P0=1, r=4/5, delta=-2 atan(1/100), Y0=-r exp(i delta). Thus cos delta=9999/10001, sin delta=-200/10001 and all coordinates below are rational. For sigma_-=99/100 and sigma_+=101/100 put
    D=P0-Y0, t_j=1/(1+sigma_j^2), h_j=sigma_j*t_j,
    X_j=Y0+(t_j+i h_j)D,
    Z_j=Y0+((1-t_j)-i h_j)D.
Then X_j+Z_j=Y0+P0 and the two leg vectors X_j-Y0, Z_j-Y0 are perpendicular because h_j^2=t_j(1-t_j). The oriented aspect is |Z_j-Y0|/|X_j-Y0|=sigma_j. Each rectangle X_j,Y0,Z_j,P0 is positive, genuine, and the two rectangles share the actual P0,Y0 diagonal. In particular no equality of these common vertices forces a square.

The following loose bounds follow by rational substitution and squaring (decimals denote rationals):
    .9152 < R_X- < .9154,  .9132 < R_X+ < .9135,
    .8975 < R_Z+ < .8978,  .8955 < R_Z- < .8959,
    R_Y=.8.
For both X, .09<Re X<.12 and .90<Im X<.92; for both Z, .08<Re Z<.11 and -.90<Im Z<-.89. Hence their argument lifts satisfy
    pi/2-.14 < theta_Xj < pi/2,
    3pi/2 < theta_Zj < 3pi/2+.13.
Also theta_Y in (pi-.03,pi). Set c=.99, epsilon=acos c, with .14<epsilon<.15. The angular separation of the two X directions is <.14, so their closing chord lies entirely at radius at least .9132*cos(.14)>.8978. Indeed take projection on either X endpoint's unit radial direction and use cos(.14)>=1-.14^2/2. Thus this chord and the entire arc to be used between the X marks are outside the disk of both Z and Y observers.

Let H be the unit disk truncated by Re z<=c, A=exp(i epsilon), B=exp(-i epsilon). For every psi in [epsilon,2pi-epsilon], rotate P0,Y0,X_j,Z_j by exp(i psi). Then P lies on the long supporting circle arc; all five true marks remain strictly interior H. Their radii are strictly ordered
    R_X- > R_X+ > R_Z+ > R_Z- > R_Y.
Every true mark sweeps a long circular arc at its radius, missing angular gap (theta-epsilon,theta+epsilon).

## One simple detour containing all five long arcs

Keep the outer unit-circle arc A->B; replace hull face B->A by a detour. Its radial descent from B encounters radii in descending order. Traverse the X- and X+ long arcs CLOCKWISE from their lower gap endpoints theta-epsilon to upper endpoints theta+epsilon (using decreasing lifts through almost a full turn); pass through the gap CENTERS of the Z+ and Z- circles. Then traverse the Y long arc clockwise from its lower gap endpoint to its upper. On radial ascent from Y to A, traverse the Z- and Z+ long arcs COUNTERCLOCKWISE from upper gap endpoint to lower; pass the gap centers of both X circles. Connect B,A radially to a radius c'=.97 and join to the outer X circle. Thus the five complete circular arc pieces occur in actual positive order
    X- arc, X+ arc, Y arc, Z- arc, Z+ arc.
Both rectangle orders are therefore X_j,Y,Z_j,P.

Here is an exact disjoint routing rule for the connectors. On each annulus between consecutive radii, angular lifts on the radial descent interpolate AFFINELY with radius between the stated physical endpoint lifts: use representatives theta_Xj+-epsilon near pi/2, theta_Zj near 3pi/2, theta_Y-epsilon near pi, and -epsilon at the outer entry. Lifts may be reset by 2pi when reading a physical circular endpoint. In each annulus separately choose the ascending endpoint lift at each edge to lie strictly between the descending endpoint lift and that lift+2pi (there is exactly one such representative since the angles differ). Interpolate them affinely too. At every common radius the difference remains in (0,2pi), so the two connectors are disjoint. At each circular level the opposite channel passes through the gap center or incident long-arc endpoint as designated, and no connector meets a nonincident arc. All connectors have monotone radius, so no self intersections except intended joins. The outer radial joins at A/B are disjoint; other radii <=c'<c ensure interior H. This gives a simple detour B->A, with exactly the long outer arc providing all extreme points and the hull face endpoints spanning the face. It is one maximal support-free cell J. The positive orientation is that of the outer arc. Both rotating rectangle families lie identically in this fixed J except their common P on the complementary supporting arc.

## Exact common split labels via two annular twists

All genuine true and split winding labels are constant in psi for each family, by continuous actual chord-closed loops and their observers (no chord hits the observer in these noncollinear triangles). Evaluate at any fixed psi just above epsilon, chosen small enough that psi<.16. All the following geometric checks are invariant under common rotation except for the explicitly fixed connector angles.

First n_Xj=0: the Y->Z_j boundary arc lies in the disk radius R_Zj, as does its chord. This uses the ascending Z- before Z+ order.

The loop X+->Y+YX+ misses BOTH outward radial rays from Z_j, whose angles are theta_Zj+psi in (3pi/2+.14,3pi/2+.29). In fact the X+ suffix near theta_X++epsilon misses these rays. The descent connectors after it go through Z+ and Z- gap centers before reaching Y, so their relevant lifted angles never exceed 3pi/2+.13 (and are positive, avoiding translated ray residues). At radii below R_Z- all remaining points cannot hit either outward ray. The Y prefix has radius .8. The closing chord from Y to X+ also misses both rays: after rotation back, both chord endpoints have positive imaginary parts whereas both Z outward rays have negative imaginary parts. Thus this loop has winding zero at both observers.

Let w be the winding of the actual arc X-->X+ closed by chord X+X- about any inner observer. The entire loop is outside radius .8978 (arc radii >=R_X+, and the chord bound above), so w is the SAME integer for Y, Z-, Z+. The triangle of straight chords through X-,X+,Y misses Z- because the three vertices have positive imaginary parts and Z- negative after rotation back. Chord-loop additivity now gives n_Z-=w and n_Z+=0. Similarly, writing p_j=wind(P->X_j+X_jP;Y), one has p_+-p_-=w, since the triangle P,X-,X+ lies in positive real half-plane and misses Y after rotation back.

Apply an integral annular Dehn twist about origin supported strictly between the radii R_X+ and R_X-. It fixes the inner disk pointwise, the outer region pointwise, and all actual mark coordinates. The intervening descent connector crosses this annulus once, so the difference of lifted angle change about origin on X-->X+ is any prescribed integer multiple of 2pi. Its closing chord is unchanged. Thus choose the integer to set w=0, also at all three inner observers (difference loop lies outside the inner disk). The X+->Y loop and all Y->Z_j loops are fixed. Now n_Xj=n_Zj=0 and therefore n_Yj=0 by the positive-order triangle winding identity. Moreover p_+=p_- exactly. All retained actual arcs remain simple via a homeomorphism, the circular pieces are fixed, and radius support remains within H.

Both split observer windings alpha,beta at P are zero by its supporting halfplane. The two genuine P-split triangle identities give a_j=-p_j, b_j=-r_j. Also p_j+r_j=n_Yj=0: the splitting straight triangle P,X_j,Z_j excludes Y (Y is the opposite rectangle vertex), so its chord correction has zero winding. Finally apply one integral annular twist between R_X- and c' strictly inside H, fixing all inner circular pieces and the outer support arc. The descent P->X_j crosses its annulus once, increasing both p_j by the same prescribed integer. Old true loops/chords remain unchanged. Choose the integer to obtain any common p!=0. Then both families have identical desired genuine labels
    n=0, a=-b!=0, p=-a, r=a, alpha=beta=0.
The entire continuous rotating families, positive sizes, fixed two aspects, common actual P/Y pair and maximal cell J survive both twists.

## Scope and missing degree

This is a single embedded Jordan geometry with two synchronized genuine opposite-aspect rectangle families, sharing the diagonal and all split labels, across EVERY exposed support outside closed J. It refutes any approach trying to finish merely from existence of such a common pair or common-P connected sweep (or continuous fixed-sign families across every support). It does not establish odd COMPLETE rectangle fixed-P or global gap degrees. In fact the simple concentric local graph scheme cannot give transverse fixed-P rectangle roots: the rectangle identity |X|^2+|Z|^2=|Y|^2+|P|^2 makes the three local radial equations dependent when all three prescribed radii are fixed and the base rectangle is on those circles. No local odd-component assertion is made. The curve may contain squares elsewhere; no counterexample to Toeplitz or to an argument using the genuine complete odd degree is claimed. No Lean statement.

See the [nonrigid perturbation](paired-rectangle-local-degree-countermodel.md) for local transverse odd support-row roots on both families. The current concentric construction alone does not prove those local degrees.
