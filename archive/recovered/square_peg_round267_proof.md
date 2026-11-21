# Round 267 — Infinitely many squares on one double-spiral Jordan curve

This is a case-specific asymptotic argument, **not** a proof of Toeplitz's general square-peg conjecture.

## Curve

For t >= 0 let

    r(t) = 1/log(e+t),
    q(t) = (r(t)+r(t+2*pi))/2,
    A(t) = r(t) exp(it),
    B(t) = q(t) exp(it).

Follow A inward from t=0 to the origin, then follow B outward from
t=infinity to t=0, and join their outer endpoints radially. The
inequalities r(t+2*pi)<q(t)<r(t) show that this is a Jordan curve.

## Proposition

This curve contains infinitely many distinct order-preserving inscribed
squares, whose side lengths approach zero.

## Coordinates and a continuous turn index

Fix a large theta and a *real* auxiliary turn index k. Set

    t0=theta,
    t1=theta+2*pi*k+pi/2+delta,
    t2=t1+pi/2+alpha,
    t3=theta-pi/2-beta.

Define four points

    z0 = r(t0) exp(i theta),
    z1 = r(t1) exp(i(theta+pi/2+delta)),
    z2 = q(t2) exp(i(theta+pi+delta+alpha)),
    z3 = q(t3) exp(i(theta-pi/2-beta)).

For *integer* k, all four points are on the original spiral in Jordan
order A(t0), A(t1), B(t2), B(t3). For noninteger k they are only
auxiliary interpolated points; this distinction is essential.

Normalize wj=zj/r(theta). Set

    C = w0+w2-w1-w3                (two real equations),
    P = Re((w2-w0) conj(w3-w1))    (one real equation),
    H = |w0|^2+|w2|^2-|w1|^2-|w3|^2.

C=P=H=0 is equivalent to the four vertices forming a square near the
positively ordered unit-circle configuration (1,i,-1,-i): C=0 says the
diagonals have a common midpoint; P=0 says they are perpendicular; H=0
then says the diagonals are equal in length.

## Uniform three-equation implicit-function step

Consider theta -> infinity, with k chosen so t1/theta belongs to [2,4].
Then the radii of all four normalized vertices tend uniformly to 1.
At delta=alpha=beta=0 the normalized vertices approach (1,i,-1,-i)
after rotation. The derivative of (Re C,Im C,P) with respect to
(delta,alpha,beta) tends uniformly to

     [ 1   0   1 ]
     [-1  -1   0 ]
     [ 0   2   2 ]

whose determinant is -4. The parameter-dependent implicit-function
theorem supplies unique delta,alpha,beta=O(1/log(theta)) satisfying
C=P=0, uniformly on this range. Their first partial derivatives in
theta and k are O(1/(theta log(theta))).

## The fourth scalar equation

Put h(t)=-(r(t)^2)'=2/((e+t)log(e+t)^3). Because
q(t)=r(t+pi)+O(r''(t)), and using the radial definitions,

    [r(theta)^2 H]/h(theta)
     = (pi/2-beta) - (3*pi/2+alpha)*h(t1)/h(theta)
       + O(1/theta)

uniformly for t1/theta in [2,4]. The derivatives of the remainder
have the corresponding one-order-faster bounds; the derivatives of
delta,alpha,beta are lower order.

For lambda=t1/theta, h(t1)/h(theta) ->1/lambda uniformly when lambda
is in [2,4]. The normalized fourth equation therefore tends to

    (pi/2)*(1-3/lambda).

It is negative at lambda=2 and positive at lambda=4. Moreover its
partial derivative with respect to k is positive for sufficiently
large theta. Thus for each large theta there is a unique real
k=kappa(theta) satisfying H=0 and t1/theta in [2,4].

At this root lambda->3. Differentiating the implicit equation gives

    kappa'(theta)
      = [(t1/theta)-1]/(2*pi) + o(1)
      -> 1/pi.

In particular, for sufficiently large theta,

    kappa(theta+2*pi)-kappa(theta) > 1.

By continuity, every such full-turn interval contains a theta at
which kappa(theta) is an integer. At each integer crossing, all four
vertices are on the actual Jordan curve and form a nondegenerate
order-preserving square. Choosing disjoint full-turn intervals whose
theta tend to infinity gives infinitely many distinct squares.

Since the normalized vertices tend to (1,i,-1,-i), their sides obey

    s(theta) ~ sqrt(2)*r(theta) = sqrt(2)/log(e+theta) -> 0.

## Caution

The uniform asymptotic remainder and its first derivatives are the
technical estimates that must be included in a journal-level write-up.
The calculation above gives their sources and orders, but it has not
undergone external mathematical review. A theorem for this special
curve does not control local mod-2 parity for arbitrary Jordan curves.