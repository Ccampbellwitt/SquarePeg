# Phase-modulated spirals: failure of envelope closeness and a four-variable lattice certificate

## 1. An embedded divergent-area counterexample to relative radial comparison

For p>=1 let a(theta)=2+cos(2 theta), and define the actual open spiral
 gamma(theta)=(a(theta)/theta)^(1/(2p))*exp(i theta), theta>=1.
It approaches the origin and is embedded: equality of two nonzero points would require the arguments to differ by 2pi times an integer, making their positive a-values equal, and then equality of radii forces the angles equal. Its polar swept area diverges because r²(theta)>=(1/theta)^(1/p). Its radius is not eventually monotone: the derivative of a(theta)/theta has both signs arbitrarily far out, for example at phases with a'=2 and a'=-2.

For squared radius s>0 small, all hits satisfy s^(-p)<=theta<=3*s^(-p). Both extreme bounds are approached within a bounded additive error. Write X=s^(-p). Choose a phase minimum m=pi/2+k*pi in [X,X+pi), then the preceding phase maximum m-pi/2 is positive and <3X for small s. At the minimum the squared radius is <=s and at the preceding maximum it is >=s, so there is a hit in [m-pi/2,m]; any such hit has angle >=X and <=X+pi. Likewise choose a phase maximum M=k*pi in (3X-pi,3X], then at M the radius squared is >=s and at the following phase minimum M+pi/2 it is <=s for small s. There is a hit in [M,M+pi/2], hence between 3X-pi and 3X. By compactness of the full level set the extreme hit times exist. Their ratio tends to 3. Both hit sequences tend to infinity.

Thus no single positive reference law psi(s), monotone or not, can satisfy theta=psi(s)+o(psi(s)) uniformly on the approaching tail, since along the same radii that would force the ratio of these extreme angles to tend to 1. This directly refutes deriving the hypothesis of PR90 solely from embeddedness, even for a strictly increasing angular parameter and divergent swept area. The example is not square-free; the next section proves square existence.

## 2. Four independent integer-turn constraints

Use a square in normalized coordinates with complex vertices
 W_j=exp(i t)*(x+i*y+q*i^j), j=0,1,2,3,
where q>0, and choose parameters near (q,x,y,t)=(1,0,0,pi/4). All vertices are nonzero and have continuous lifted arguments beta_j near t+j*pi/2. For physical vertices sqrt(e)*W_j, e>0, membership in the phase-modulated spiral is equivalent to
 a(beta_j)/(e^p*|W_j|^(2p))-beta_j in 2pi*Z
for each j, provided the resulting lifted angles are >=1. Indeed a is 2pi-periodic, and the angle prescribed by the squared radius relation is positive and tends uniformly to infinity on a fixed small compact parameter box as e tends to zero. Hence that angle is a valid original parameter exactly when the angular congruence holds.

Define the four-coordinate map D_j=a(beta_j)/|W_j|^(2p). Exact membership requires D-e^p*beta in the lattice 2pi*e^p*Z^4. In contrast to the three-coordinate lattice construction for phase-independent laws, the absolute orientation t is a fourth variable: rotating the square generally changes a at the vertices.

## 3. Nonzero rank at a centered reference square

At the base point all |W_j|=1 and a(beta_j)=2. The angular derivatives a'(beta_j) alternate -2,+2,-2,+2. In local x,y coordinates the derivatives of beta_j are respectively (0,1),(-1,0),(0,-1),(1,0), with d beta_j / dt=1 and d beta_j / dq=0. The squared-radius derivatives in q,x,y are (2,2,0),(2,0,2),(2,-2,0),(2,0,-2); the t derivative vanishes.

The derivative of D, in columns (q,x,y,t), is therefore
 [-4p,-4p,-2,-2;
  -4p,-2,-4p, 2;
  -4p, 4p, 2,-2;
  -4p, 2, 4p, 2].
It has trivial kernel for p>=1: adding opposite rows forces q=t=0 for a vector in the kernel, and subtracting opposite rows gives y=-2p*x and x=-2p*y. Thus (4p²-1)*x=0, so x=y=0. In particular at p=1 its determinant is -768. The inverse function theorem gives a local inverse of D on an open neighborhood of its base image.

## 4. Robust lattice target

Take a closed Euclidean ball K of positive radius h centered at the base image and inside that open neighborhood. Its inverse image under the local inverse is compact. Choose k_e from 2pi*e^p*Z^4 by rounding the four coordinates of the center; its distance from the center is at most 2pi*e^p. The continuous map
 y -> k_e+e^p*beta(D^(-1)(y))
sends K into itself for sufficiently small e because beta is bounded on the compact inverse image and both terms of the displacement from the center tend to zero. Brouwer's fixed point theorem yields y with y-e^p*beta(D^(-1)(y))=k_e. At the corresponding square parameters all four actual angle congruences hold, hence all vertices of sqrt(e)*W_j lie on the original spiral. Its diameter 2q*sqrt(e) is positive and tends to zero; q is bounded away from zero on the chosen parameter neighborhood.

This proves exact squares at arbitrarily small positive scales for the full p>=1 phase-modulated family above, despite persistent relative envelope separation. No approximating-curve limit or continuous inverse radial selection is used.

More generally, for a positive C^1 periodic phase factor a and p>0, the same construction works whenever the four-coordinate leading map a(arg W_j)/|W_j|^(2p) has an invertible derivative at some nondegenerate square with vertices away from the origin. This rank criterion is sufficient, not necessary; for a constant a the orientation column vanishes, so the preceding three-variable method is appropriate instead. Uniform small normalized perturbations of the exact four-coordinate equations on the compact inverse-image ball are also tolerated by the fixed-point argument.

## 5. Scope and verification

This is a paper-level proof for a specific family and a conditional phase-dependent sufficient criterion. It does not show that a general embedded winding arc has a phase-dependent radial model or that its limiting phase map has full rank. Angular envelope closeness has been disproved as a universal intermediate claim, not the Square Peg Conjecture. The obstruction and construction concern an actual fixed open arc; connecting such results to winding concentration on approximants of arbitrary Jordan curves remains open.

The supporting Lean additions in BoundedTurning.lean certify the scalar relative-envelope obstruction at exact ratio >=3 and trivial kernel of the displayed rank matrix for p>=1. The asymptotic envelope estimate, calculus, inverse-function theorem and Brouwer lattice argument remain paper-level. No priority or general conjecture claim is made.
