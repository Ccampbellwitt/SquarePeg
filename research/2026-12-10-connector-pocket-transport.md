# Connector transport, protected witness contact, and pocket degree

Status: paper-level conditional results with supporting Lean coordinate certificates. No general Square Peg proof. This note consolidates the recent connector discussion, not a claim of novelty.

## 1. Local continuation with graph companions

For an anchor P=(X,Y) on a genuine continuous connector and B=(f(y),y), C=(g(z),z) on two genuine graph strands, impose C=B+J(B-P), with J the positive quarter turn. The equations are
z=y+f(y)-X and y=Y+f(y)-g(y+f(y)-X).
If f,g have Lipschitz constants at most 1/10, extend by clamping their finite domains. The right side of the second equation is a contraction in y with constant at most 21/100. Its unique solution depends continuously on the anchor; the fourth point is P+J(B-P)=(X+Y-y,Y+f(y)-X). If the anchor moves by at most e in each coordinate, the absolute changes u=|Delta y| and v=|Delta z| satisfy u<=.21u+1.1e and v<=1.1u+e, hence u<=110e/79 and v<=200e/79. A chart margin m>3e preserves the genuine contact domains. Noncollapse also persists locally near a noncollapsed solution. This is only local: a connector can escape a finite chart.

## 2. A disjoint witness allows intermediate collapse

Let A,K be disjoint compact subarcs of the original Jordan curve Gamma, d=dist(A,K)>0, and p,q the endpoints of K. A candidate square is P,P+v,P+v+Jv,P+Jv, with P on A. Allow v=0. If the opposite-vertex loop O avoids p,q and has different indices about them, it meets K by connectedness of K. At such a contact sqrt(2)|v|=|O-P|>=d. If the other two vertices are only approximate contacts with errors tending to zero, compactness at these witness intersections produces an exact square, since P,O range in fixed compact disjoint arcs and v is bounded by their separation above. A closed path of exact contacts is a special case. A path ending at collapsed configurations can be closed by an anchor path in A; that closing path misses K and is itself a family of collapsed contacts.

The assertion is conditional on loops with the specified index difference. Regularization does not automatically construct those loops, and the lower bound is for a fixed witness pair, not a uniform bound across shrinking pockets. The existing moving-contact degree theorem in moving-contact-degree-index.md is the appropriate tool when an oriented cycle must be extracted without continuous selection.

## 3. Graph-free corridor transport theorem

Let B(s)=(a+e_B(s),y(s)), C(t)=(b+e_C(t),z(t)), s,t in [0,1], be genuine boundary subarcs, with |e_B|,|e_C|<=e, h=b-a>2e, e>=0. The longitudinal endpoint values y(0)=y_-, y(1)=y_+, z(0)=z_-, z(1)=z_+ are strictly ordered (reverse each parameter if necessary). No monotonicity of the interior heights is required. Define the exact square in cyclic order B,C,Q,P by P=B+J(C-B), Q=C+J(C-B). Its side is at least h-2e>0.

Define L(U,V)=(U-h,V+U-b). Expanding gives
P=(a+e_B+y-z, y+h+e_C-e_B),
Q=(b+e_C+y-z, z+h+e_C-e_B),
P-L(Q)=(e_B-e_C,-e_C).
Thus |P-L(Q)|<=sqrt(5)e. At Q=(U,V), the inverse-height constraints are
z-(V-h)=e_B-e_C,
y-(U-b+V-h)=e_B-2e_C.
Their errors are bounded by 2e and 3e respectively.

Let A be a genuine boundary arc closed by a genuine straight crosscut sigma, with Jordan pocket D (the bounded open component of A union sigma). Let K:[0,1]->Gamma be a genuine witness arc. Assume for every K(r)=(U,V) that
y_-+3e < U-b+V-h < y_+-3e,
z_-+2e < V-h < z_+-2e.
Also assume dist(L(K),sigma)>sqrt(5)e, L(K(0)) in D at distance >sqrt(5)e from its boundary, and L(K(1)) outside closure(D) at distance >sqrt(5)e from its boundary.

Claim: these four genuine arcs contain an exact nondegenerate square.

Proof. The target Q=K(r) has total degree +1 on the open parameter box (0,1)^2. First replace each transverse error by its multiple lambda in [0,1]; the inverse-height inequalities hold uniformly, so no solution is on a parameter face. Next replace y(s),z(t) by linear interpolants of their endpoints; the endpoints stay fixed, so the same face exclusion holds with zero transverse errors. The resulting affine map (s,t)->(b+y-z,z+h) has positive determinant (y_+-y_-)(z_+-z_-). The strict padding gives one interior preimage. Homotopy invariance proves the stated degree.

Restrict the original domain to the open set U_D={(s,t) in (0,1)^2:P(s,t) in D}. If no square occurs, no Q=K(r) solution meets its boundary: the parameter faces are excluded by padding, P on sigma is excluded by the transport bound and chord clearance, and P on A would give all four genuine contacts. These exclusions also hold on the closure of the parameter box, including any intersection of boundary pieces. For the initial target every solution lies in U_D by the endpoint clearance, so its degree is +1 by excision. For the terminal target none does, so its degree is zero. Target homotopy invariance on the fixed bounded open U_D gives a contradiction. Hence an exact square occurs, with side at least h-2e. This argument does not assume unique preimages or a continuous solution branch.

## 4. Relation to the active proof objective

The prior paired-strand and nested-pocket extraction results give genuine crosscuts and small widths, not necessarily the two aligned long corridors and a transported witness with these strict endpoint, padding and chord-avoidance margins. That geometric implication remains open. In particular narrowness alone, the fixed completion spiral, or a high count of radial crossings cannot supply it. The alternative disjoint-witness index route in section 2 remains available when the corridor criterion fails.

Relevant earlier work: compact-completion-degree (2026-12-05), moving-contact-degree-index, opposite-vertex-index-certificate, spiral-completion-locus-winding-audit (2026-12-09), direct-completion-degree-gap-audit (2026-12-08), and the interleaved winding extraction (2026-12-05). See the living roadmap in docs/proof-roadmap.md.

Lean module ConnectorPocketTransport.lean certifies the square algebra, exact affine error, squared norm bound, inverse-height and padding estimates, side bound, local continuation scalar inequalities and witness noncollapse. Banach fixed points, winding, compactness, Jordan separation and degree invariance as used above are mathematical arguments here, not Lean formalizations. No independent proof review is claimed.
