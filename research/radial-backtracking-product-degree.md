# Radial crossing transfer by a seven-dimensional product degree

## Conditional paper theorem

Let gamma:[0,T)->C\{0} be continuous, with gamma(t)->0 as t->T (T may be infinite). Write s(t)=|gamma(t)|² and choose a continuous lifted argument theta(t). Suppose a continuous strictly decreasing reference law psi:(0,s0]->R tends to +infinity at zero and integral_0^s0 psi(s) ds diverges. Assume, on the approaching tail,
  theta(t)-psi(s(t)) = o(psi(s(t))).
Then gamma contains exact nondegenerate squares of diameters tending to zero, conditional on the paper-level degree boxes of PR89 (and its PR85 dependency). No radial or angular monotonicity of gamma is assumed. Embeddedness is not needed for the conclusion, although it is relevant to Jordan arcs.

## 1. Robust reference boxes

By PR89, along a sequence of selected scales e_n, lambda_n ->0 with e_n>=lambda_n/4, A_n=2^n->infinity, the normalized law F_n(z)=psi(e_n+lambda_n*z)/A_n is bounded by 2 on compact subsets of I=(-1/4,infinity). The construction gives a fixed compact three-parameter box Q with a continuous (possibly n-dependent) choice of square vertices W_j(x), x in Q, whose radii squared are e_n+lambda_n*z_j(x). All z_j lie in a fixed compact subinterval of I, and the vertices are nonzero, distinct, with continuous bounded lifted arguments beta_j near their four quadrant directions. The square has diameter positive and tending uniformly to zero.

The three relative angular differences of the reference spiral, corrected by the beta differences, divided by A_n and transformed by the invertible map M(d1,d2,d3)=(d2/2,(d3-d1)/2,(d2-d1-d3)/2), form a continuous map G_n:Q->R³. There are targets k_n in M((2pi/A_n)Z³) such that G_n-k_n has strict opposing coordinate face signs on Q, with uniform margin m>0 for sufficiently large n (permute or reverse coordinates as needed). This is stronger than mere existence of a reference square. It is exactly the output of the case-by-case proof of PR89.

## 2. Extract radial crossings on the original arc

Choose fixed numbers L<H in I enclosing all z_j strictly, with a positive margin. For each n sufficiently large the arc has a tail subinterval [a_n,b_n] whose squared radius starts at e_n+lambda_n*H and ends at e_n+lambda_n*L, staying between these values in between. To obtain it, start from any fixed point of the approaching tail with positive radius exceeding the upper endpoint for sufficiently large n. Take the first hit of the lower radius after that point (exists since s(t)->0); then take the last hit of the upper radius before that first lower hit. Continuity proves the assertion. Moreover a_n approaches T: on every fixed compact parameter prefix the positive radius has a positive minimum, whereas the upper and lower endpoints tend to zero.

Parameterize this subarc in reverse by r in [0,1] so its normalized squared radius S_n(r)=(s(r)-e_n)/lambda_n starts at L and ends at H, but need not be monotone. Write Theta_n(r) for the actual continuous lifted argument of the same point. From the hypothesis on the tail and 0<F_n<=2, there are eta_n->0 with
 |Theta_n(r)/A_n-F_n(S_n(r))| <=2 eta_n
uniformly for r in [0,1]. There is no need for continuous choices of inverse radii, which may not exist.

## 3. Product system for four actual vertices

Use the product box Q x [0,1]^4 with four independent arc parameters r_j. Define four radial residuals
 R_j(x,r)=S_n(r_j)-z_j(x).
On the r_j=0 and r_j=1 faces they have strict opposite signs, independent of the other variables. Let B_n(x,r) denote the three transformed normalized relative angular differences made with Theta_n(r_j) instead of the reference angles psi(|W_j(x)|²), retaining the same geometric beta_j corrections. Both maps are continuous.

At a common zero of the four radial residuals, S_n(r_j)=z_j(x) for all j, so the angle comparison above implies
 ||B_n(x,r)-G_n(x)||_infinity <=4 eta_n
by the harmonic coefficients (each opposite difference is an average of two errors; the alternating component is half the sum of four signed errors).

Consider the homotopy of maps to R^7
  (R_0,R_1,R_2,R_3, (1-h)*(G_n-k_n)+h*(B_n-k_n)),
for h in [0,1]. A zero cannot occur on an arc parameter face, since the corresponding radial residual has a fixed nonzero sign. On a Q face a zero would first require every radial residual to vanish. There the error bound applies and, for 4 eta_n<m, the angular coordinate corresponding to that Q face retains its nonzero sign throughout the homotopy. Thus the homotopy is boundary-zero-free.

At h=0 the seven coordinates have strict opposing signs on their respective face pairs, so their Brouwer degree is nonzero: after reordering/reorienting coordinates, the straight-line homotopy to an affine coordinate map centered in the box is boundary-zero-free. The same nonzero degree holds at h=1. Hence the actual coupled system has a zero in the product interior.

At this zero each actual arc point has squared radius |W_j|². The angular equation B_n=k_n means precisely that the three relative angle discrepancies belong to 2pi Z, since M is invertible and k_n lies in the transformed lattice. A common rotation therefore maps the four W_j to the four actual arc points. They are distinct because the square is nondegenerate. Diameters tend to zero as in the reference boxes.

The four independent parameters need not occur in square order along the arc. This theorem asserts ordinary square existence, not prescribed cyclic order.

## 4. Scope

Relative angular control is a substantive hypothesis, not a consequence of winding concentration or simple embeddedness. The proof tolerates repeated radial visits and angular backtracking even when the absolute angular error is unbounded, provided the normalized error on the selected windows tends uniformly to zero. A finite-window version only requires the error to be smaller than the available face-sign margin at the radial matches. Such estimates could apply to more general crossings if established independently.

For an arbitrary Jordan curve, the concentration argument so far uses approximants and does not establish a fixed arc approaching a point with this kind of radial-angle relation. Nor does this transfer exclude collapse of squares found only on approximants. The next task is to determine whether a fixed-curve cross-scale winding argument can produce a robust radial comparison, or whether there are concrete counterexamples to that intermediate implication.

Lean additions certify elementary relative-error normalization, harmonic error propagation and radial endpoint signs only. The seven-dimensional Brouwer degree argument and its PR89/PR85 dependencies remain paper-level and require independent mathematical review. No general Square Peg proof or literature priority is claimed.
