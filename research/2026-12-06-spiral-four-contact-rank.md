# Four-contact rank, arbitrary modulation, and scale transfer

Paper-level results with scalar Lean certificates. This note audits the recent spiral work, using exact-square parametrization from PR170 and the genuine-strand extraction of PR167. It does not prove that arbitrary winding strands are angular graphs, or establish the general conjecture. No novelty claim.

## 1. Transfer lemma

Let g>0 be 2pi-periodic C1 and Phi(re^(i theta))=r²/g(theta), extended by zero at the origin. Parametrize exact squares by Q=(a,a+v,a+Jv,a+(I+J)v), J=90-degree rotation. Let T(a,v)=(Phi(Q_j)) in this order. Suppose all vertices are nonzero, v!=0 and DT invertible at a configuration Q*. Set lambda_j=Phi(Q*_j)>0.

For gamma(t)=sqrt(A(t)g(t))exp(it), assume A positive continuous tending to zero, with A(t+u)/A(t)->1 uniformly for |u|<=2pi. Choose tau_j by A(tau_j)=r² lambda_j for r->0 (IVT, tau_j->infinity). Choose integers n_j and continuous local arguments so t_j(Q)=2pi n_j+arg Q_j differ from tau_j by <=2pi on a small square parameter neighborhood. In inverse T coordinates choose a fixed box around lambda. The four contact residuals Phi(Q_j)-A(t_j)/r² have strict opposite signs on opposite faces of the box for all small r, by uniform slow change. Poincare-Miranda supplies exact rQ_j=gamma(t_j). Side r|v|>0, all four tend to origin. Power-law A=t^-p meets these assumptions for any p>0.

## 2. Audited first rank test at an anchored square

Write h=1/g, k=h'/h. At a=0,v=e^(i theta), the three nonzero vertices have gradients b=grad Phi(v), d=grad Phi(Jv), c=grad Phi((I+J)v). The three rows are (b,b),(d,-Jd),(c,(I-J)c). Any dependence alpha,beta,gamma gives beta(I+J)d+gamma Jc=0; none of the coefficients can vanish in a nontrivial dependence. Thus c parallel (I-J)d and b parallel Jd. The gradient at re^(i theta) is rh(2e+kJe), so this requires k(theta)=k(theta+pi/4)=k(theta+pi/2). If these are not all equal, rank three; the last two columns have rank two by the same rotated-gradient formula. Its kernel (u,w) has u!=0. Move a to epsilon u. The first row is (epsilon grad Phi(u),0), and its product with (u,w) is 2epsilon Phi(u)>0 by Euler homogeneity. Dividing the first row by epsilon and passing to zero gives a nonsingular matrix. Hence a genuine nonzero four-contact square exists. If k is pi/4-periodic for all theta, integrating and using full periodicity shows h is pi/4-periodic. The next lemma bypasses this exception for nonconstant C2 profiles.

## 3. NEW stronger small-square rank test (all nonconstant C2 modulation)

Take a=e^(i theta), v=l a with l>0 small. Rotate coordinates so a=(1,0). Set
 A=2h, B=h', C=2h+h'' at theta.
 Then grad Phi(a)=(A,B), Hessian Phi(a)=[[A,B],[B,C]]. Let G(s)=grad Phi(1,s) in rotated coordinates. Since Phi is homogeneous of degree 2, the gradients at Q0,Q1,Q3,Q2 are respectively
 g0=G(0), g1=(1+l)g0, g3=G(l), g2=(1+l)G(l/(1+l)).
 Here G is C1, G'(0)=(B,C). In particular
 g2-g1-g3+g0=o(l²):
 expand G(l)-G(0)=lG'(0)+o(l), and G(l/(1+l))-G(l)=(-l²/(1+l))(G'(0)+o(1)) using continuity of G'. This needs C2, not C3, for Phi.

 Restrict the last three rows of DT to the kernel of its first row by taking the a-direction u=(-B,A), and the two v-coordinate directions. Write D=AC-B². Their rows are
 R1=(0,g1x,g1y),
 R3=(lD+o(l),g3y,-g3x),
 R2=(g2 dot u,g2x+g2y,g2y-g2x).
 Subtract R1+R3 from R2. The new first entry is o(l²); the other entries are 2Bl+o(l), (C-A)l+o(l). Expanding the resulting 3x3 determinant yields
 det = -l² (AC-B²) [A(C-A)-2B²] + o(l²).
 (The o(l²) first entry multiplies bounded terms, so it is harmless.) Nonzero determinant is equivalent to invertibility of DT, since the first row is nonzero.

 With k=(log h)', k'=(log h)'', the two factors are
 AC-B²=h²(4+2k'+k²),
 A(C-A)-2B²=2h² k'.
 If h is nonconstant C2 periodic, k cannot be constant; periodicity implies k'>0 at some phase (MVT). At that phase both factors are strictly positive. Thus for every nonconstant positive C2 modulation there is a four-contact rank square of arbitrarily small relative side l in the normalized annulus. This includes every nonconstant 45-degree-periodic profile and needs no symmetry case split.

 Together with section 1 this proves exact squares accumulating at the origin for every such nonconstant modulation and every slowly changing envelope A, even if its integral is finite. The rank proof can use scales arbitrarily close to one another since all four Phi values approach h(theta) as l->0.

## 4. Constant modulation with power-law decay

For g constant, T is singular because squared Euclidean norms satisfy the alternating identity for every square. Use the previous three-contact continuation instead: fix normalized first vertex 1 and square center z=x+iy, Q1=i+(1-i)z, Q2=-1+2z, Q3=-i+(1+i)z. At zero drift the adjacent contact residuals have derivative [[-2,2],[-2,-2]], determinant 8. For L=2pi m, offsets a=L+pi/2, b=L+3pi/2, d=2L+3pi, solve the adjacent equations with continuous z(t) for t comparable to L² by the IFT. Then z=O(1/L), angular corrections xi_j=O(1/L). The opposite residual is
 1+(1+(d+xi2)/t)^(-p)-(1+(a+xi1)/t)^(-p)-(1+(b+xi3)/t)^(-p)
 =-p*pi/t+p(p+1)L²/t²+o(L^-2),
 uniformly on compact positive t/L² intervals. Taylor expansion and d-a-b=pi give the formula; angular errors are O(L^-3). Signs at t=(p+1)L²/(2pi) and t=2(p+1)L²/pi are opposite. IVT gives four exact contacts and side sqrt(2f(t))*|1-z|>0. Same proof works for a positive C2 envelope with tA'/A->-p and t²A''/A->p(p+1), by Taylor's integral remainder uniformly for offsets O(sqrt t). This covers the constant case with power-law or smoothly regularly varying envelope, not arbitrary slowly changing envelopes.

## 5. Nonseparable profile transfer

The small-square rank test is local in scale. Suppose a sequence of genuine winding arcs, normalized by radii r_n, contains for every lambda in a fixed neighborhood of h(theta) a genuine angular graph with squared-radius profile uniformly approaching lambda*g(phi) on an open angle interval around theta. The selected graphs may come from entirely different strands/turns; no global factorization is needed. Choose the small rank square of section 3 so its four vertices are in that angle interval and its four Phi values lie in the available scale neighborhood. Independently select the four angular graphs approximating the required levels. In inverse T coordinates the contact residuals Phi(Q_j)-F_{j,n}(arg Q_j)/g(arg Q_j) have the same strict face signs as section 1. Miranda gives genuine exact squares, with side >=c r_n. No differentiability of the approximating arcs is needed. Only the limiting g is C2 (or C1 satisfying section 2 rank test).

The remaining extraction problem is to derive this *simultaneous nearby-scale angular-graph coverage* from the nested opposite-winding strips of PR167/171. Hausdorff recurrence at one scale alone does not supply it, and arbitrary simple strands need not be angular graphs. This is an explicit open bridge, not an assertion that the general conjecture follows. Earlier informal monotone-profile and higher-order asymptotic arguments are not included as verified results here; the rank and power-law proofs above are self-contained.

Lean checks scalar determinant identities, sign and face bounds, and exact square balance. It does not formalize the IFT, Miranda, angular graph extraction, or asymptotic estimates.
