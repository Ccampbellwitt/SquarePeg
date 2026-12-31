# Sharp empty-disk protection of a diagonal boundary mark

**Paper geometry, model-free.** A square prediction Q need not be
genuine, but the three other corners are genuine. The result
applies even at arbitrarily folded arms.

Normalize A=(0,0), B=(1,0), C=(0,1), Q=(1,1) by side length s>0.
Suppose R=A+λ(Q-A), 0<λ<1, is on the curve. Let an open disk of
radius D tangent at R avoid *all four square vertices*, including
the nongenuine Q. This last condition is automatic for an exterior
tangent disk when Q is interior, and for an interior tangent disk
when Q is exterior.

## 1. Exact sharp bound

Write (x,y) for the displacement from R to the disk center divided
by s. The four empty-disk comparisons have form
2(x,y)·(V-R)≤|V-R|² in normalized coordinates. Put
u=x+y, v=x-y and L=λ²+(1-λ)². Avoidance of A,Q gives
\[
 -\lambda\le u\le1-\lambda,
\]
and avoidance of B,C gives
\[
 |v|\le L-(1-2\lambda)u.
\]
Using t=u+λ∈[0,1], the latter upper bound is
z=(1-t)(1-λ)+tλ. Then
\[
 L-u^2-z^2=(1+(2\lambda-1)^2)t(1-t)\ge0.
\]
Since v²≤z² and D²/s²=x²+y²=(u²+v²)/2, this proves
\[
 \boxed{D\le\frac{s}{\sqrt2}
                 \sqrt{\lambda^2+(1-\lambda)^2}
              <\frac{s}{\sqrt2}.}
\]
The bound is sharp under the four point comparisons: the endpoints
(u,v)=(-λ,±(1-λ)) and (1-λ,±λ) attain equality in the first inequality.
At λ=1/2 the exact bound is D≤s/2. There is no angular estimate
and no requirement that R be bounded away from either end of AQ.

Any fixed tangent disk of the corresponding sign therefore
excludes R at side s≤√2 D. The contact parameters of interior
tangent disks are dense, as are those of exterior tangent disks,
by taking nearest boundary points to centers approaching the
curve. A finite list yields uniform *marker-parameter* cuts for
diagonal-marked small-side families. This is independent of the
true-observer labels and of a starting spiral. It does not by
itself exclude escape around the cuts at large side.

## 2. Limits of the bound: side markers

R on the open side BQ has only the B,Q vertical constraints and
one-sided horizontal constraints from A,C. Its empty-disk center
can move arbitrarily far in the opposite horizontal direction.
There is even an exact family of actual reverse-order Jordan
polygons with inside Q, side s=1, R=(1,1/2), and exterior tangent
disk radius D≥1. Set ε=1/(64D) and take positive polygon order
\[
 B,A,R,(1,3/4),(1+\epsilon,5/4),C,(-2,1),(-2,-1),(1,-1).
\]
The polygon is simple, Q is interior, and the disk centered at
(1+D,1/2) touches R and misses its edges. On the only edges with
x>1, y≥3/4 and x−1≤ε, so (y−1/2)²≥1/16>2Dε.
The remainder is in x≤1. The disk center is exterior, hence so
is the disk interior. These polygons are NOT square-free examples.
They show that the uniform diagonal protection cannot simply
be asserted for BQ/CQ.

The exact rational test also checks a reverse-order polygon
attaining the diagonal bound at λ=1/2:
\[
 A,C,(1/2,1/2),(1,1/2),B,(2,0),(2,2),(-1,2),(-1,-1).
\]
Here Q is inside and the disk centered at (1/2,0) with radius
1/2 is exterior and tangent at R. Independent integer arithmetic
replayed both polygon checks and grid test; Python CI pending.

## 3. A conditional same-point gap-switch exclusion

In the geometric order A,B,C, put lifts a<b<c<a+1 and r=c-a.
For reverse-interior selected marks, R is a strict combination
of genuine T and interior Q, so R lies strictly inside the convex
hull and avoids every supporting point, globally at every side.
A true observer with absolute opposite-arc turn >180° also avoids
every supporting cut. Two distinct fixed support parameters allow
each protected coordinate to be lifted in its fixed open interval.
If its physical limit is the same p at both ends of a continuation,
its lifts return to the same p in that interval (choose cuts away
from p). Hence if A,C are both protected, a same-p return at r→1
from r→0 is impossible: c-a cannot go to one with both lifts
returning to their start.

If the mark is of type BQ, its parameter x obeys c<x<a+1.
At a same-p switch from r→0 to r→1 the terminal lifts have
a=p+k,c=p+k+1 and necessarily x=p+k+1. Protection of x
fixes x=p, so k=-1. If A is also protected (wide true observer)
then a=p instead, contradiction. These are sufficient conditions,
not a model-free selection that guarantees them. The [gap-switch
example](marker-gap-switch.md) has only B protected and an A-type
marker and evades them. In the exterior-positive branch
small-side disk cuts for R do not ensure a globally fixed lift
at large sides, so the same argument may not be made for that
branch without additional protection.

[Lean scalar bounds](../SquarePeg/DiagonalMarkerDisk.lean) are
submitted for CI. Euclid derived the bound and protection;
Erdős independently proved sharpness and the side polygon
obstruction. Lead integrated the algebraic proof and exact
regression [test_diagonal_marker_disk.py](../tests/test_diagonal_marker_disk.py).
All actual global pairing and escape dependencies remain open.
