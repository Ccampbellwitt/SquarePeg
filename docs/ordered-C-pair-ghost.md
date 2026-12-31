# k=1 ordered ray markers can both be unprotected at C contact

Pointwise local countermodel only; not a counterexample to the Square Peg
conjecture, an odd complete global class, the properness of an ordered
marker pair, or the complete C-marker elimination argument.

Use the exact rational 65-vertex polygon generated in
`test_k1_ordered_pair_unprotected.py` (detached source blob
`97f988162aa6a4036c67c703bfefb08bba4eec19`), with positive orientation
and convex hull vertices `P,S,B,C,D`. Its only support vertices are
at polygon indices 0,27,62,63,64. Thus the open cells
C=(P,S), D=(S,B) are genuine. Set P=(0,0), R=(1000,0),
T=(2000,0), S1=(3000,0), S0=(3050,0), W=(400,0),
Y=(1000,1000), Z=(0,1000). The physical order is P<W<R<T<S1<S0.
The actual boundary order is P,S1,R,X,S0,S,W,T,Y,Z,B,
where X=(500,0). At R actual, exact winding values are
k=1, a=-1, b=1, p=1, r=-1, alpha=beta=u=v=nY=h=0.
The complete W odd half-angle level is (2k-1)pi.

The prefix marker S1 lies before R in actual order and has genuine
complementary loop wind G(S1)=wind(R→P+PR;S1)=0. Virtual disk
winding at S1 is 1, using P→S (mouth) then reversed actual S←R,
then RP. The tail marker S0 lies after R and has genuine prefix
winding F(S0)/(2pi)=wind(P→R+RP;S0)=0. Consequently the physical
ordered-pair condition S1 before S0 along the ray, together with virtual
label 1 at S1 and virtual label 0 at S0, does NOT force either marker
to carry a nonzero genuine loop winding upon contact.

This is also the limit of pointwise predicted configurations on the
same polygon. For 999≤x<1000, put R_x=(x,0), Y_x=(x,1000)
on the actual YZ segment. The exact ray segment [R_999,R] has
only its R endpoint meeting the boundary C (the two incident
edges). At R_999, wind(D_X;R_999)=-1 and wind(Gamma;R_999)=0.
Hence every R_x lies strictly inside the old exterior pocket D_X,
strictly outside Gamma. The virtual prefix winding about S1 via
mouth and reverse R→S tail followed by R→R_x is 1, and that about
S0 via actual P→R followed by R→R_x is 0. These disk paths avoid
the relevant boundary observer and can be replaced by interior disk
paths; all labels persist by continuity as x approaches 1000.
The other old labels persist from their genuine values at contact,
using virtual paths with a short terminal R→R_x segment to
extend the relevant old R loops. The actual supporting P and
old W,T marks remain unchanged. If a positive unequal aspect
is desired throughout the endpoint approach, apply the linear
map (x,y)→(x,2y) or (x,y)→(x,y/2); it preserves all winding signs,
support cells, order and positive sizes.

A simple order-charge proof independently predicts the k=1
pattern: along [T,far], let n(Q)=wind(actual P→R+RP;Q),
d(Q)=1[int D_X]. At prefix hits n+d is the alternative disk
winding and is continuous, while at tail hits n is continuous.
Wrong-prefix virtual label m parity is the endpoint jump of
1[n≥m]; correct-tail virtual label m parity is the endpoint
jump of 1[n+d≥m+1]. Thus when n(T)=1,n(far)=0, virtual-m=1
is odd wrong-prefix and virtual-m=0 odd correct-tail. This
does not settle the ordered pair degree in one block, but it
prevents deriving genuine nonzero winding protection merely by
choosing labels 1 and 0 physically ordered.

Important caveat: the *pair* can still be protected at a collapse by
joint physical order. If both markers are C, R and all rectangle
vertices co-collapse at S, the correct-tail S0 is trapped in the
short C tail R→S and thus co-collapses. S1 is physically between
T and S0 and co-collapses as well. This example does not refute
such joint protection. The full C-contact marker elimination
uses both chronology sectors, so this example is consistent
with its unit complete fiber calculation.

Verification: the source performs rational determinant, winding,
simplicity, adjacent overlap and convex-hull tests. An equivalent
all-integer JavaScript check (coordinates scaled by their common
denominator) passed. The Python test is supplied for CI; local
Python execution was unavailable in this research session.
