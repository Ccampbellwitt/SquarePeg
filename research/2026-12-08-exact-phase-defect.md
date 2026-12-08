# Exact phase defect, narrow-gap forcing and terminal rigidity audit

Scope: paper-level conditional square forcing, not a general proof. Lean checks eight polynomial or linear identities/inequalities. No claim of Lean verification of contraction, degree, topology, asymptotics or literature novelty.

## 1. Exact angular defect (new)

Use a reference origin disjoint from the vertices. For a square z_j=c+i^j v, put t_j=|z_j|^2 and T=arg(z_0 z_2/(z_1 z_3)). Then t0+t2=t1+t3 and
 Im[(c^2-v^2) conjugate(c^2+v^2)] = 2 Im(c^2 conjugate(v^2)) = (t0-t2)(t1-t3)/4.
For anchor squared radius X=t0 and increments a=t1-X, b=t3-X, this gives the exact identity
 sin T = (b^2-a^2)/(4 sqrt(X(X+a)(X+b)(X+a+b))).
Choose the small-square branch z0=P, z1=P(1+w), z3=P(1+iw), z2=P(1+(1+i)w), X=|P|^2. The inverse function theorem applied to (2 Re w+|w|^2,-2 Im w+|w|^2) yields analytic reconstruction for small |a|+|b| uniformly on compact positive X intervals. On this branch T is small and equals arcsin of the displayed ratio. Its expansion is
 T=(b^2-a^2)/(4X^2)+(a-b)(a+b)^2/(4X^3)+O((|a|+|b|)^4).
The exact formula avoids subtracting uncontrolled Taylor errors when a and b are almost equal. The arguments alpha1,alpha2,alpha3 of the three ratios are smooth with uniformly bounded first derivatives in a,b. In particular alpha3-alpha1=(a+b)/(2X)+O((|a|+|b|)^2).

## 2. Local contact theorem and terminal phase audit

Reference passages with lifted phase kx+e_j may backtrack. For anchor phase kX+d, let A,B be integer multiples of 2pi/k and A_j=(A,A+B,B). Reconstruct using a,b equal to x1-X,x3-X clamped to padded windows around A,B. With F_j=k(x_j-X-A_j)+e_j-d-alpha_j and F4=d+e2-e1-e3-T, exactly F2-F1-F3-F4=k(x2-x1-x3+X). Uniform phase bounds on the target windows suffice if e_j are temporarily clamped everywhere to those bounds. Contact-face signs follow from radial endpoint bracketing and sufficiently wide k-scaled windows; at a zero the clamping is inactive. Opposite strict F4 signs on the anchor faces give an exact square by Poincare-Miranda. The anchor and three contacts must be genuine and the radial increments bounded away from zero at the chosen scale.

At terminal squared radius B0 of a reference band [1,B0], use rounded A=-h,B=-2h; assume h small relative to band width, kh large and errors <=h^2/100. All targets stay padded while |X-B0|<=h/2. Uniform positive T between .4 h^2 and 1.1 h^2 follows when B0<=1.1 and rounding/correction is sufficiently small relative to h. An anchor phase from |d|<=h^2/100 to d=2h^2 forces opposite F4 signs, hence a square of side >=h/3 after smallness choices. Swap A,B for negative phase. Thus departure delta=2h^2 costs radial escape >=h/2 in a square-free curve. This does not bound the number of escapes or extend affine compatibility into new bands. The two-completion-barrier construction discussed in chat also requires a rigorous compact-continuum crossing/degree continuation argument; do not use it as an unconditional extraction theorem.

## 3. Close-phase forcing: broad-gap regime

Consider two genuine paths spanning a fixed squared-radius interval [1,1+b0], with phase kx+e and kx+delta+e', respectively. k->infinity, delta->0 positive, errors uniformly o(delta). Choose X_-=1+b0/4, X_0=1+b0/2, X_+=1+3b0/4. Anchor traverses [X_-,X_+] on second path; three independent parameters on first. If k sqrt(delta)->infinity, choose lattice A≈sqrt(delta), B≈sqrt(1+4 X_0^2) sqrt(delta). Use the contact box above and fixed correction width 2/k. At any zero clamping inactive since d and alpha_j=o(1). Uniformly across boxes T/delta=X_0^2/X^2+o(1); F4 has opposite strict signs at X_-, X_+. Hence exact squares of side comparable to sqrt(delta). No monotonicity or parametric selection needed.

## 4. NEW: equal-lattice narrow-gap regime

Suppose instead k delta->0 but k^3 delta->infinity (and errors uniformly o(delta) as before). Set A=B to the nearest multiple of 2pi/k to sqrt(2 X_0^3 k delta). Then A->0, kA->infinity, A^2/(2k delta)->X_0^3. For each anchor and each triple of contact parameters, treat their phase errors e_j and d=delta+e_P as fixed numbers. Solve the two auxiliary equations
 a=A+(d+alpha1(a,b;X)-e1)/k,
 b=A+(d+alpha3(a,b;X)-e3)/k.
On the box |a-A|,|b-A|<=2/k the right side maps into the interior for large k (alpha_j=O(A+1/k), d,e_j=o(1)). It is a contraction in the sup norm since the phase derivatives are bounded independently of k, so its unique solution depends continuously on all the parameters. This is a reconstruction, not selection of genuine curve contacts. Uniformly a=A(1+o(1)), b=A(1+o(1)).
 Subtracting gives k(b-a)=alpha3-alpha1+e1-e3=(A/X)(1+o(1)).
Here e1-e3=o(delta)=o(A), and A->0, 1/k=o(A). The exact sine identity yields, uniformly on the entire parameter product,
 T=A^2/(2k X^3)(1+o(1)), hence T/delta=(X_0/X)^3+o(1).
Use residuals G1=k(x1-X-a), G3=k(x3-X-b), G2=k(x2-X-2A)+e2-d-alpha2, G4=d+e2-e1-e3-T. All three contact-face signs hold on the fixed reference passage endpoint faces since X ranges in the strictly padded interval and A->0. G4 is negative at X_- and positive at X_+ by the displayed estimate. Poincare-Miranda gives a simultaneous zero. The auxiliary equations make G1,G3 the original equal-lattice phase residuals; the exact cancellation then proves x2=X+a+b. All contacts are genuine and match reconstructed phases modulo 2pi. Side length is comparable to A, hence sqrt(k delta). This improves the small separation threshold from k^2 delta->infinity to k^3 delta->infinity. In particular, combining sections 3 and 4 by subsequence contradiction gives square existence for all sufficiently advanced configurations with delta->0, k^3 delta->infinity and errors o(delta): any bad subsequence has a further subsequence with k delta->0 or k delta bounded below, in the latter case k sqrt(delta)->infinity. This is conditional on two full genuine phase-compatible passages, not extracted from arbitrary Jordan curves.

## 5. Winding/energy connection and unresolved obstruction

A large number of turns alone cannot force many radial escapes: take two disjoint strands N^(-1/2) sqrt(x) exp(i(2pi N x/b0+j phi)), j=0,1, on a fixed positive padded interval containing [1,1+b0], joined by aligned circular caps. The reference subarc closed with its radial chord has winding N on the open central disk of radius N^(-1/2), so its integrated absolute winding >=pi. Total radial variation of both strands and caps is O(N^(-1/2)). These examples have exact squares on the caps (PR180); they refute only a proposed radial-escape count/variation implication, not the conjecture. Earlier paired-pocket estimates and conformal energy bounds do not currently imply either affine phase extraction or a lower separation in the new forbidden interval. Extremely close phase groups (including delta=O(k^-3) or uncontrolled errors), macroscopic phase separation, irregular terminal behavior, and nonmonotone radial extraction remain open. Neither the dyadic displacement criterion (PR181) nor the exact phase mechanism proves the unrestricted conjecture.

References: PR179, PR180, PR181; Asano-Ike arXiv:2412.21057 and 2609.11598; Li-Pan arXiv:2609.04918; Matschke arXiv:1001.0186. Standard Poincare-Miranda and contraction mapping theorems.
