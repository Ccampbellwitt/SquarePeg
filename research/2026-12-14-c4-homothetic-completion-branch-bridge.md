# C4-G — Homothetic completion inheritance: fixed-sign branch bridge and separator exclusion

2026-12-14. PAPER LEVEL. Main C4, following global-fourth-contact-degree.md. The aim is to force actual smaller exact triples on the essential four-contact relation, not simply another short chord. We use the existing smaller-triple relative lift and the actual exchange separator when available. The result isolates a connected obstruction in the exact homothetic geometry, with controlled limiting attachments; it rules out the two-collapse-attachment escape in three sign sectors in the no-short-triple exchange branch. No full C4 closure.

## 1. Exact setup and smaller-triple lift

Use the compact connected essential four-contact family K4 from global-fourth-contact-degree.md, on the hypothetical fixed square-free Jordan curve Gamma. The original triple consists of A,B,H genuine, Q exterior off original collapse, with AB and HQ perpendicular equal diagonals. X lies on [H,Q] and is genuine. Let Z={X=H}, which may contain noncollapsed original triples as well as original collapse. The relative phase F=alpha(X)/alpha(H) has no real lift zero on Z.

Write l=|HX|, let b=max_K4 l, and M=max_L |AB| for the full proper boundary L. The preceding theorem gives 0<b<M. Define the two homothetic completions P,R of the chord HX using the ordinary perpendicular-completion formulas, assigning their order continuously using the original A,B:
    P=H+t(A-H), R=H+t(B-H), t=|HX|/|AB|
at noncollapsed original triples. At original collapse set both to H. The formulas are continuous also there, since 0<=t<=1 and the original vertices coalesce. At X=H both P,R equal H. At all other points P,R are the two exact square completions of HX.

If the entire compact genuine exact-triple sublevel of diagonal length <=b has no real relative leg lift, compact component extraction already gives an actual essential exact-triple continuum of maximum diagonal <=b<M. This is a strict descent below the full proper-boundary cap, not necessarily below the global minimum M_*.

Hence assume that sublevel has a real lift ell, zero on its collapsed triples. Put
    E={k in K4: P in Gamma or R in Gamma}.
This closed set includes Z. At every point of E outside Z exactly one of P,R is genuine by square exclusion. The unique genuine completion Y extends continuously over Z by Y=H. Thus
    ell_E(k)=ell(H,X,Y)-ell(X,H,Y)
is a real lift of F on E, zero on Z, using the exact smaller triple formulas with HX as diagonal. This is a SINGLE prescription on the entire good locus, even across its different contact labels; no independently chosen incompatible lifts for P and R are used.

Define g=min(dist(P,Gamma),dist(R,Gamma)), so E={g=0}. Extend ell_E by Tietze to K4, and principal-correct on a neighborhood N of E, obtaining an actual real lift ell_N agreeing with ell_E on E. Choose c0>0 so {g<=c0} is contained in N. Shrink c0 if needed so ell_N is bounded on that compact set. This construction uses no bound on clearance as l tends to zero.

## 2. A protected connected bridge with one fixed sign pair

For EVERY 0<c<c0, write D_c={g<=c}, on which ell_N is a lift. For each sign pair (sigma,tau) in {+,-}^2 define the compact subset
    B_{c,sigma,tau}={g>=c, sigma*f(P)>0, tau*f(R)>0},
where f is signed distance, positive inside. Since g>=c, the strict sign tests are closed relative to this compact set. The four sets are pairwise disjoint. Their points satisfy l>=sqrt(2)c, because dist(P,Gamma)<=|P-H|=l/sqrt(2) and H genuine. In particular the canonical forward offset u(H,X) in (0,1) is continuous on their union. On the overlap with D_c (g=c), the difference
    q=ell_N-u
is continuous integer-valued with finitely many possible values, since ell_N is bounded independently of c and 0<u<1.

Suppose for a fixed c that every connected component of every B_{c,sigma,tau} meets at most one of the prescribed q-label sets on its overlap. Then q extends to a continuous integer-valued function j on each B_{c,sigma,tau}. Indeed each component, by compactness and component=quasicomponent, has a clopen neighborhood missing all labels other than the one it meets (or all labels if it meets none); a finite clopen refinement gives a finite disjoint partition and assign the required label on each piece, arbitrary zero on unlabeled pieces. Thus u+j lifts F on each sector and agrees with ell_N on its overlap with D_c. Closed pasting gives a real lift on all K4 zero on Z, contradiction.

Therefore at EVERY sufficiently small positive c there is one compact connected component B_c of a SINGLE sign sector B_{c,sigma,tau} which meets two DIFFERENT prescribed integer labels. Throughout B_c the four original points A,B,H,X are distinct genuine, the two homothetic completion points are both off Gamma with distances >=c, and their inside/outside signs are fixed. This is a genuinely protected connected bridge in the exact four-contact geometry, not an unequal-leg right-angle relation, a pointwise short chord or a mere phase-band surjection. Its two marked attachment points are on g=c. No continuous path in the component is assumed.

## 3. Limiting attachment alternative without a new extremal scale

Take c_j tending to zero. The sign pair and two distinct ordered integer labels q1<q2 can be held fixed along a subsequence (only finitely many possibilities by the bounded lift). Choose the two marked points at each j, pass to a Hausdorff-convergent subsequence of B_{c_j} in K4, and take convergent subsequences of the marks. The limit B is a compact connected subset of the closure of the SAME sign sector, with two marked points e1,e2 in E. At an attachment outside Z, u is continuous, and ell_N agrees with ell_E on E; hence
    ell_E(e_i)-u(e_i)=q_i.
At an attachment in Z, ell_N tends to zero and u along the corresponding sequence tends to either 0 or 1: passing to a subsequence if needed follows from the genuine endpoint ratio tending to one. The label is respectively 0 or -1. In particular the two-collapse case must have labels {0,-1} and opposite canonical approaches. The original triple need not collapse at every point of Z; we do not silently replace this coincidence by original collapse. The two exact noncollapsed attachment points with different labels are distinct.

Thus the limit has either two noncollapsed smaller exact-triple attachments with incompatible branches of the SAME lift ell_E, one such attachment and a collapsed HX attachment, or two collapsed HX attachments with opposite forward-offset approaches. In the last case B itself has nonliftable phase relative to coincidence: a hypothetical zero-normalized lift on B extends and principal-corrects near B; its difference from u is a constant integer on each sufficiently late connected B_{c_j}. The marked endpoint difference tends to plus or minus one, although the two lift values tend to zero, contradiction. This last case is a true essential CHORD family contained in the closed fixed-sign region, not an exact-triple continuum. In the other cases different ell_E labels do not by themselves imply that B or its good subset is essential; the missing issue is continuation across the sign region, not a new scalar estimate.

## 4. Use the old minimum-exchange separator to exclude three of the two-collapse sectors

In the surviving no-exact-triple exchange branch of critical-exchange-odd-lens-barrier.md and leg-separator-contact-phase-localization.md, there is a compact connected genuine swap-invariant ordered chord separator K_ex, disjoint from the two diagonal ends, whose two perpendicular completions are STRICTLY interior on every chord. It separates the ordered cylinder ends t=0 and t=1. The selected sign is interior. Use that actual separator, not a conjectured one for every Gamma.

Suppose the two-collapse attachment alternative of section 3 occurs in a sector with at least one negative completion sign, i.e. (+,-), (-,+), or (-,-). For each j, the continuous image of B_{c_j} by k->(H,X) lies in the open ordered genuine chord cylinder, with at least one completion strictly exterior. The completion ordering may be either convention but this property is invariant under swap. Thus its image avoids K_ex. Since the two marked endpoint offsets approach 0 and 1, for sufficiently large j the connected image meets both end collars of K_ex. This contradicts its actual separation property. Therefore the two-collapse escape in these THREE sectors is impossible in that exchange branch.

Consequently in that branch, if no strict smaller essential triple has already been obtained, either there is a homothetic branch bridge in the both-interior completion sector, or its limiting attachments include at least one actual smaller noncollapsed exact triple. This is a rigorous use of the existing constraints on the SAME four-contact configurations. It does not eliminate the both-interior sector, and an isolated exact smaller triple is not an essential smaller triple. If the no-exact-triple exchange separator premise is absent, retain all four two-collapse possibilities. In particular the global opposite-exterior proper boundary alone does not guarantee this separator.

## 5. Exact closing obligation

We have not forced an essential locus E, a fourth square vertex, or a smaller essential exact triple. The substantive remaining task is to rule out the incompatible branch bridge on the actual homothetic geometry. The old separator removes the uncharged two-collapse escape outside the both-interior quadrant, but the two noncollapsed or mixed attachment cases may survive even there. To finish via descent one must transport the two unequal branch attachments through actual smaller triples, or prove a contradiction to the fixed-sign connected family (especially the both-interior case). Do not assume a path in B, comparable shrinking scales, or a globally square-free realization of a local countermodel. The previous local ellipse and convex polygon examples prevent a pointwise completion inference. R4 remains an independent aside. No new extremal scale or scalar-only Lean statement; topological gluing and extraction remain paper-level. C4 and ROOT OPEN.
