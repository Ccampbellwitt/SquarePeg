# The alternating signed selector

Use [the positive-order selector](2026-12-16-c4-exterior-positive.md) §§5–6 and its notation. Write I_A(x,y)
for the signed positive-order degree localized to the two indicated
integers, with orientation as in [the signed phase calculation](2026-12-16-c4-exterior-vector.md). For any function
ψ:ℤ→ℤ put

    T(x,y)=(−1−y,−x),       d(x,y)=(−1)^x ψ(x+y),
    a=d∘T⁻¹,               b=d∘T.

The weighted degree sum vanishes.

    Σ [a(x,y) I_C(x,y)+d(x,y) I_D(x,y)+b(x,y) I_B(x,y)] = 0.

Only finitely many summands occur at the fixed angular cut.

Indeed T²(x,y)=(x−1,y+1), so d∘T²=−d and b=−a.
In the finite-grid computation use the arrows out of an allowed
root j with coefficients a,d,b to C,D,B respectively, each
multiplied by (−1)^j. At each vertex the incoming and outgoing
sums agree over the integers. In positive order the two adjacent
states agree, so their contributions cancel by a+b=0, and the
opposite state is identical. In reverse order there is nothing
to check. In order 0213 write s for the state at 1. The other
state at 2 is Ts. Vertex 0 receives −b(s)+d(Ts)=0. Vertex 3
receives −d(s)+a(Ts)=0. At 1 the incoming b(Ts)=−d(s) equals
the outgoing sum. At 2 the incoming −a(s)=d(Ts) equals the
outgoing sum. This proves the claim for every rotated labeling.

Use the sum of arrow coefficients times

    1_{gap>h} − 1_{backward}

in the signed grid formula. The second sum is independent of
linearization by the incidence identity. The weight vanishes at
collapse, as before. A single rotation negates the weight, which
compensates for the sign of the orientation on the four curve
parameters (the square residual transformation preserves orientation).
At the ellipse the first sum vanishes since each target type has
constant indicator across roots. The backward contributions of
C and B are −a and −b, respectively, and those of D cancel.
Thus the initial and terminal weighted counts both vanish.

One may avoid orienting the quotient by summing on the full grid.
At a face for an arrow from j the signed jump in the weight
equals the coefficient times the sign of increase of the gap.
Cyclic relabeling of the face to put j first changes its rooted
degree by (−1)^j and identifies the localized state. Thus the
total sum is four times the sum of the three weighted rooted
cut degrees. The signed boundary formula makes this zero.
Finally the exterior transfer has the same orientation sign
for each of the three targets because the two complex equations and
the order of the four variables on the depth-zero face are
identical, and the last scalar is in each case the positive
forward angle of the selected gap. Any common sign therefore
drops out, giving the asserted identity.

If any integer I_C(x,y) or I_B(x,y) is nonzero, the acute
component selection works with signed degree because the clopen
arguments need only finite additivity and nonzero total weight.
Otherwise for every t we obtain

    Σ_{x+y=t} (−1)^x I_D(x,y)=0.

Hence the sums over odd and even x at that t agree as integers.
By the mod-two selector (1) the total over odd x is odd, so
the full positive-order I_D is congruent to 2 modulo 4.
In particular the nonzero D alternative cannot consist of
oppositely signed canceling pairs alone. The all-orders diagonal
identity then forces a reverse-order contribution of opposite
total. This does not itself rule out the D alternative.
