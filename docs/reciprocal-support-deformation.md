# Reciprocal support deformation: marker-only to a two-wide marked true label

**Conditional paper extension of the support-to-rhombus deformation.**
It converts an odd actual marker-only class with original true
vector zero into an odd actual marked class whose original
right-isosceles triangle has two wide true observers. It does
not force a square or an odd unweighted full triangle label.

## 1. Degree chart audit for the first support-to-rhombus step

Assume an actual marker-only class of positive order X,Y,Z,M,
original true n=(0,0,0), and subtriangle labels
    a=-b!=0, p=-a, r=a, alpha=beta=0.
All three true marks are wide, M narrow. Assume odd marked
YM gap degree. Fix an odd protected Y cell J and support M=P
outside its closure by the actual sheared-row theorem. The
chord D=P-Y is uniformly nonzero on the closed cell.

In the actual fixed-M chart use A=(X-Y)/D, B=(Z-Y)/D.
The original triangle residual A-iB (complex), collinearity
Im(A+B) (real), and inserted graph t-Re(A+B)/2 (real) are a
fixed invertible real linear combination of the complex rows
    A-t(1+i), B-t(1-i).
Both linear collections in (A,B,t) have the same dimension-one
kernel, so graph insertion and invertible row change identify
their mod-two degrees. The strict open marker condition
on actual roots is t>1/2, lambda=1/(2t). Independent true
boundary-parameter elimination in collars gives the two
scalar prediction tests in (Y parameter,t), of odd degree.

Deform to A=t(1+i*kappa), B=t(1-i*kappa), kappa>=1.
All four marks are distinct and both subtriangles noncollinear
in t in [1/2,1], kappa in [1,K], Y in J; their genuine
true labels and cyclic order select compact clopen roots.
Wide Y excludes the J walls, wide X,Z excludes t=1 at
support M (their average would be M). The kappa=K face
is impossible for large K by |X-Z|=2t*kappa*|D|.
The corner t=1/2,kappa=1 is an excluded square. Original
q=0 is automatic for t>1/2 at support M, as Y+2tD lies
beyond M outside the hull. No prediction label is carried
through t=1/2.

Only the kappa=1 and t=1/2 selected box faces can be
nonempty, with roots separated from edges and rejected
roots. Ordinary mod-two boundary-degree conservation gives
odd exit t=1/2 degree: a compact polyhedral isolator with
zero-free lateral walls has closed oriented boundary
two-cycle, on which the total degree of the two real
residual rows into R^2 is zero. No regular-path assumption.

For the exit, common midpoint A+B-1 (complex), perpendicular
Re(A-B) (real), and simple graph kappa-Im(A-B) (real) also
give an invertible linear row change to
    A-(1+i*kappa)/2, B-(1-i*kappa)/2.
The odd M=P exit is the actual selected long-diagonal
rhombus class, kappa=|X-Z|/|Y-M|>1. No unweighted oddness.

Properness: adjacent collision collapses all marks by equal
sides. Opposite collision forces an intervening cyclic
mark to collide by inverse parameter continuity, then
diagonal midpoint identity collapses the fourth. Thus
all marks separated on compact positive sides, each
positive pair gap has side floor, every pair gap end
collapses all. On compact YM-gap bands kappa bounded
by diameter/min|D|, and kappa=1 excluded by square
absence. The support shear gives odd global selected
YM gap degree if needed. Original true n and genuine
subtriangle labels may be retained; extra arbitrary
projection weights may not be transported.

## 2. Swap opposite marks on the rhombus

Relabel
    Y'=M, M'=Y, X'=Z, Z'=X.
This is a cyclic shift of the actual order. The new
subtriangle labels are exactly
    a'=b=-a, b'=a, p'=beta=0, r'=alpha=0,
    alpha'=r=a, beta'=p=-a.
Y' is narrow and X',Z',M' are wide. The fixed support is
now Y'=P; protected M' lies in the old Y cell J.

The new TRUE triangle vector is nonzero. In the old
subtriangle Y,Z,M, b at Z sums the indices of the
M-to-X and X-to-Y arcs closed separately, about Z:
the difference straight triangle M,X,Y excludes Z
(on the opposite side of YM from X). These two
indices are new n_X' and old n_Z. Thus n_X'=b-n_Z=-a.
Likewise a=n_X+n_Z' by splitting Y-to-M at Z;
the difference straight triangle Y,Z,M excludes X.
At Y' the split opposite-arc windings sum p'+r'=0;
the intervening triangle Z',M',X' excludes Y'.
Therefore the new actual true vector is
    (n_X', n_Y', n_Z')=(-a,0,a).
This uses the original n=0 retained in the first
deformation.

## 3. Reciprocal shape EXIT, not a square limit

In the odd fixed-Y'=P rhombus row let M' vary in J,
D'=M'-P with positive uniform floor. Swapping the
opposite marks exchanges the scalar prediction rows,
harmless modulo two. At t=1/2 the exact predictions are
    X'=P+t(1+i*kappa)D', Z'=P+t(1-i*kappa)D',
kappa>1.

Extend these same predictions on a new compact box
M' in closed J, t in [1/2,T], kappa in [1,K].
Choose T,K large to exclude their outer faces by
|X'-Z'|=2t*kappa*|D'|. NO t=1 cutoff is needed:
it was specific to the old marker being the support,
not to the present arrangement. Retain the genuine
new subtriangle labels, actual order, new true vector
above, and protected M' cell. All marks are distinct,
triangles noncollinear, M' wide excludes cell walls,
corner t=1/2,kappa=1 is a forbidden square.
No missing-corner sign, q label, or arbitrary
inherited weight is transported during moving shape.

The only selected faces can be t=1/2 and kappa=1.
The first odd row therefore gives odd kappa=1
exit at t>1/2 by the same compact boundary parity.
This is an actual right-isosceles triangle at Y'
with genuine open diagonal marker M', lambda=1/(2t),
new true vector (-a,0,a). The new subtriangle
labels are precisely Y'-narrow mode. Refine q/sign
only after reaching this actual target if desired.

Global actual recut: use protected M' as first
parameter and append h-h_P(M') to the same marker
scalar prediction rows over a compact positive
band containing the cut graph with strict end
clearance. Its graph degree is the odd fixed-Y'
row, so homotopy to a fixed-gap row and gap
continuation give odd global selected M'Y' degree.
All actual markers remain distinct on positive
side bands: opposite-arc order excludes M'=Y',
square exclusion excludes M'=W', and the other
true marks are off the diagonal line. The marker
collapses uniformly with true side. Thus genuine
proper four-mark gap colors apply.

X',Z',M' are protected and have one color; Y'
has the opposite color by the odd marker-pair
degree. The two acute-middle true-pair gap degrees
are consequently odd, and the true right-angle-middle
degree zero. This obtains an odd actual MARKED
class with an original right-isosceles TRUE two-wide
label, not just auxiliary kite observers on an
all-zero original vector.

Projecting out the marker by its retained actual
fiber parity can give an odd globally clopen base
weight, but not an odd unrestricted full n/q class.
The full broken-chord count does not determine
arbitrary additional splits by a,b,p, marker cell,
and original labels. Repeating the half-turn can
recover the old all-zero true vector; no unbounded
growth of winding follows. The reciprocal EXIT
is not a deformation within rhombi hitting ratio
one, which would be the square.

## 4. Fixed-curve local ratio band away from one

Use the positive simple hexagon
    Y=(0,0), (.5,-1), (.5,-1.5), M=(1,0),
    (.5,1.5), (.5,1).
For EVERY kappa in [2,3], Z=(.5,-kappa/2),
X=(.5,kappa/2) lie on its vertical edges, giving
actual rhombus X,Y,Z,M with short YM and support M.
The original true windings are zero: opposite
arc at Y closed by vertical XZ lies in x>=.5,
and opposite arcs at X,Z lie in the respective
opposite lower/upper half-plane. The two leg-loop
windings alpha,beta about M are zero (loops in
x<=.5).

Choose nested closed convex topological disks D0
strictly inside D1 with the whole triangle
Y,(.5,-1.5),(.5,1.5) in int D0, D1 in x<1.
An integer annular twist between them, identity
on D0 and outside D1, is a plane homeomorphism
fixing all these marks and vertical segments,
and keeping M supporting. The old n_Y loop with
vertical closing chord XZ is carried by the map
fixing Y, so old n_Y=0. Other old n_X,n_Z and
alpha,beta are unchanged because the relevant
arcs/leg loops lie in the fixed disk. The opposite
subarcs Z-to-M and M-to-X exit and enter the annulus
in opposite directions once, by convexity on the
outer straight segments. Their twisted paths
closed by their original straight chords gain
opposite integer windings about Y. A nonzero
twist yields p=-a,r=a,alpha=beta=0,a=-b nonzero
for EVERY kappa in [2,3]. X,Y,Z wide, M narrow
and supporting. The entire local actual family
has positive size and ratio uniformly above one.

This example asserts no anchored/global odd degree
or square exclusion. It refutes only a local
geometric necessity to approach ratio one even
for a continuous actual family. In a globally odd
long-diagonal rhombus class each forced support M
needs hull cone aperture strictly greater than
2*arctan(kappa)>pi/2 because X,Z are strictly interior
hull marks. This is a conditional restriction at
sharp corners, not a universal obstruction.

Independent Erdos paper audit and reciprocal
deformation, independently checked by Euclid.
Ordinary degree assembly and the unrestricted
square theorem remain open.
