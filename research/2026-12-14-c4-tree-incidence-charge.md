# C4-G: Tree-valued coincidence and conservation of localized phase classes

2026-12-14. PAPER LEVEL, conditional on the relative phase localization and essential triple-leg incidence results in connected-leg-incidence-sweep.md. C4/ROOT OPEN.

## 1. Coincidence theorem with localization

Let K,Z,F and G be the compact phase space, collapse subset, essential phase, and abelian group of relative phase classes from section 1 of that note. Write a=[F] !=0. Let P be a finite topological tree contained in Omega, and I={(x,p): p lies on the open genuine leg AH of x}, the compact antipodal incidence over P. For any clopen V in I let c(V) in G be its localized phase class: the pinch construction gives a class constant over the connected base P, additive under finite clopen partitions, with c(I)=a. On any connected compact subbase the localization of V restricted to that subbase is the same class, by using the same separating neighborhoods and shrinking pinch supports.

Let q:I -> P be ANY continuous map, possibly depending on both p and the triple. Claim: every clopen V subset I disjoint from J={(x,p):q(x,p)=p} has c(V)=0.

If P is a singleton this is immediate. Otherwise use a finite graph presentation of P with vertices v and edges e=[v,w]. For each v and incident edge e let V_{v,e} be the part of V above v for which q lies in the component of P minus {v} containing the other end of e. These are clopen in the incidence fiber: q avoids v on V above v. The local classes a_{v,e} are defined over the singleton base, and their sum over incident e is c(V) by additivity.

Over the entire closed edge e, partition V|e by which direction the unique tree arc from p to q initially takes. The w-side is the component toward w at p in the interior of e; at p=v it is the branch containing w; at p=w it is the complement of the branch containing v (in P minus {w}). The other side is the complementary partition. These sets are clopen in V|e: in the interior of e the sign of the oriented edge projection of q minus that of p is nonzero; near an endpoint, compactness and q!=p guarantee positive separation from that endpoint for the relevant limiting pairs, so the same side remains valid. Equivalently use the unique path metric on the finite tree; the two directions are locally constant on {(p,q):p in e, q!=p} with those endpoint conventions. Both sets are clopen in I|e since V was clopen. Their relative localization classes are constant on e by the pinch lemma. Thus the class of the w-side at v equals its class at w, namely c(V)-a_{w,e}. Hence

    a_{v,e}+a_{w,e}=c(V).

Sum the vertex and edge identities. Every incidence (v,e) is counted exactly once in each sum, so |Vertices| c(V)=|Edges| c(V). A finite nonempty tree has |Vertices|-|Edges|=1, giving c(V)=0 in G, with no torsion assumption.

It follows that EVERY clopen W in I containing J has c(W)=a, because its complement has zero class. In particular J is nonempty. Refining finite clopen chain partitions of I and choosing nested pieces with nonzero class gives a connected component C projecting onto all P, meeting J, and admitting a nested basis of clopen neighborhoods of nonzero localized class: the nested pieces meet J by the preceding result and each meets every fiber by the earlier localization lemma. Compactness gives the intersection claims. Any clopen neighborhood of C contains a sufficiently late nested piece, but cancellation could make that larger neighborhood's class zero; thus only the chosen nested neighborhoods are asserted nonzero, not every larger one. No continuous section is used.

For q independent of p, existence of a coincidence is already a direct moving-center phase transfer: the angular coordinate beta_{q(x)} changes F by a relative real argument when q:K->Omega is continuous. The new point here is conservation for arbitrary q on the actual incidence relation and concentration on its coincidence locus.

## 2. Geometric application and an explicit obstacle to universal radial assignment

A sufficient exclusion would be to construct a continuous q:I->P such that every tuple with q=p would violate the known bound |B-p| >= sqrt(5) dist(p,Gamma), or would be ruled out by an actual winding/contact label. Unlike the strip test this permits branching. More generally any proposed clopen locus containing all coincidences must carry the full class a: proving its class zero would suffice.

A universal construction based only on sending B to an interior point within sqrt(5) times its boundary distance is false even for the genuine incidence geometry. Take the triangle Omega={0<y<x<2}, with B=(0,0). For any p=(s,t) in Omega, A=(s,s), H=(s,0), B are genuine boundary points, AH and HB have length s and are perpendicular, and p lies on AH. The missing Q=(0,s) is exterior. Every p is covered by such a triple with fixed B. Moreover r(p)<=|p-B| sin(pi/8) by the two supporting rays making angle pi/4. Since sin(pi/8)<1/sqrt(5), every interior p satisfies |p-B|>sqrt(5) r(p). So no assignment of this B to an interior point can satisfy the proposed radial bound, even for an actually admissible third vertex. These particular triples form a contractible one-parameter family (including collapse at B) with a relative phase lift; they are not an essential continuum. The curve itself has a square and is not a counterexample to the conjecture or the conditional essential-family theorem. The example only invalidates the shortcut using unrestricted incidence and radial geometry alone.

## 3. Next objective

Use the fixed winding labels and minimum-scale descent to eliminate the localized class of geometrically unavoidable coincidence pieces, rather than require every feasible triple to be excluded. In particular investigate whether the actual coincidence locus can be enclosed in a clopen zero-class piece under the existing square-free hypotheses. No such argument has yet been established. Keep the original shorter-completion and corridor routes; no general tree or assignment is asserted. No Lean verification or new formal theorem claimed.
