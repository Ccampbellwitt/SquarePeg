# Acute angle-wall escape for actual parallelogram/T class

Scope: exact local geometric counterexample to blanket acute-angle
compactness, not to a selected odd carrier or square existence.

The standalone rational regression
`test_acute_parallelogram_collinear_escape.py` (detached blob
`bc4dbf3a828444833dec127b54ff3eaf1df803b3`) constructs a simple
positively oriented 73-vertex polygon, with convex hull the strictly
convex pentagon P,S,B,C,D, where
P=(0,0), S=(4000,-2800), B=(6000,5000), C=(-3000,5000),
D=(-2000,1800). Only vertices at indices 0,27,70,71,72 are
on its hull. The open cells (P,S) and (S,B) are genuine.
The polygon is a rational modification of the earlier paired-marker
certificate; the generator and exact miter formulas are in the test.

Fix P=(0,0), R=(1000,0) in cell (P,S) and T=(2000,0) in (S,B).
For 0<e≤50 set
  Y_e=(2500,e), Z_e=(1500,e).
Y_e and Z_e move along actual vertical boundary edges: respectively
the segments [(2500,-50),(2500,100)] and
[(1500,-50),(1500,100)], traversed in opposite directions.
The cyclic boundary order is P,R,T,Y_e,Z_e, with R in (P,S)
and T,Y_e,Z_e in (S,B). The strict physical ray P<R<T is fixed.
The optional W=(400,0) is unchanged and satisfies h=0,
F(W)=pi.

These are genuine nondegenerate positively oriented parallelograms:
Y_e=P+(R-P)+(Z_e-P), det(R-P,Z_e-P)=1000e>0.
Their shape parameters are
  f=log(1000/sqrt(1500^2+e^2))<0,
  theta=atan(e/1500)→0.
Every geometric side length stays positive and every vertex
remains distinct. At e=0 the collinear limit is ordered physically
P,R,Z_0,T,Y_0 at x=0,1000,1500,2000,2500. It keeps the
actual cyclic order and the same genuine open cells; neither
moving vertex approaches a support, another mark, or a cell
endpoint. T remains outside every side/diagonal chord for e>0,
and stays strictly beyond R also at the limit.

The exact integer/rational winding test at e=50 gives
  k=1, a=-1, b=1, p=1, r=-1, alpha=beta=u=v=nY=h=0.
These are the original actual rectangle/T labels under
parallelogram release. Every loop is genuine for every e>0:
its observer is a different actual boundary mark outside the
loop's chosen boundary arc by fixed cyclic order, and each
vertex chord is a side or diagonal of a nondegenerate convex
parallelogram. No third vertex belongs to such a chord. The
only T winding uses P→R+RP, with T beyond R; this chord
never contains its observer. Thus each integer winding is
constant throughout e in (0,50]. At e=0 several diagonal
or opposite-chord observers can become collinear and cease
to give genuine loops; this is exactly the unguarded acute
angle wall. Nonzero p,r and k still have genuine limits
because Y_0 lies beyond both P,R and P,Z_0 and T is beyond R.
No size degeneracy or cyclic collision occurs.

This shows why the obtuse-angle wall exclusion cannot simply
be reused on the acute side, even with the complete actual
rectangle/T label system preserved and with all points in
their original cells. This example is in the f<0 aspect half.
It does not claim an odd acute escape class, any specific
degree transfer, or a square-free polygon. Additional
hypotheses may prevent such configurations in the selected
original continuation.

Verification: equivalent all-integer JavaScript calculations
with common exact coordinate denominator verified polygon/pocket
simplicity, adjacent overlap exclusion, support indices, exact
signs at e=50 and at samples e=1,1/100,1/100000, and that the
collinear Y_0 and Z_0 are on the required unique edges.
The Python regression is supplied for CI; local Python execution
was unavailable.
