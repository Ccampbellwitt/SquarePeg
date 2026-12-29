"""Canonical rhombi and the odd local ray degree on square-free spiral arms.

Use alongside test_spiral_degrees.py and the analytic reductions in
research/2026-12-16-c4-spiral-degrees.md (num=5 and pitch=+1, with
pitch=-1 for the reflected order).  This file certifies two rhombi
and exhausts the shifted-ray solutions used to compute the degree.
It uses no floating-point arithmetic and need not enumerate all rhombi.

The arc is gamma(s)=s exp(-i k log |s|), gamma(0)=0, k=2 pi/log 2.
Normalize X=gamma(-1), W=gamma(exp(-a)), and put E=exp(-i theta),
Y=X+E(W-X), Z=W+E(W-X).  We solve Im phase(Y)=Im phase(Z)=0.
The strict signs of the real parts pick the negative and positive
arms respectively.  Parameter dilation by lambda>0 acts by the
similarity lambda exp(-i k log lambda), so the two solutions can
be given any common sufficiently small side length.
"""

from spiral_intervals import HALF_K, LOG2, ONE, PI, R, S, add, cis, log, mul, norm, phase, radius


ZERO = R(0)
K = HALF_K.scale(2)
ONE_Z = ONE, ZERO
MINUS_I = ZERO, -ONE
DELTA = S // 10**8


def phase_derivative(z, dz):
    """d Im(z exp(i k log|z|)), in the real parameter direction dz."""
    log_slope = mul(dz, (z[0], -z[1]))[0] * norm(z).inv()
    delta = add(dz, mul(z, (ZERO, K * log_slope)))
    return mul(delta, cis(HALF_K * log(norm(z))))[1]


def system(a, theta):
    radial = radius(a.scale(2) * LOG2.inv())  # exp(-a)
    w = mul((radial, ZERO), cis(K * a))
    e = cis(-theta)
    step = mul(e, add(w, ONE_Z))
    y = add((-ONE, ZERO), step)
    z = add(w, step)
    wa = mul((-ONE, K), w)
    ya = mul(e, wa)
    za = add(wa, ya)
    yt = zt = mul(MINUS_I, step)
    jac = ((phase_derivative(y, ya), phase_derivative(y, yt)),
           (phase_derivative(z, za), phase_derivative(z, zt)))
    fy = phase(y, 1)
    fz = phase(z, 1)
    assert fy[0].sign() == -1 and fz[0].sign() == 1
    return (fy[1], fz[1]), jac, (y, z, w)


def mat_vec(matrix, v):
    return tuple(row[0] * v[0] + row[1] * v[1] for row in matrix)


def upper_abs(x):
    return max(abs(x.a), abs(x.b))


def certify_zero(a0, theta0):
    """Strict Poincare-Miranda signs from the interval mean value theorem.

    B is the fixed adjugate of the exact center derivative.  The
    intervals enclose its entries.  For a coordinate on a box face,
    the diagonal contribution to (B F)_i dominates both the center
    residual and the off-diagonal error.  Each of the four signs is
    strict and the preconditioned derivative is nonsingular throughout.
    """
    a = a0 + R(-DELTA, DELTA)
    theta = theta0 + R(-DELTA, DELTA)
    f0, ((u, v), (s, t)), _ = system(a0, theta0)
    det = u * t - v * s
    assert det.sign()
    adj = ((t, -v), (-s, u))
    _, jac, points = system(a, theta)
    residual = mat_vec(adj, f0)
    columns = [mat_vec(adj, col) for col in zip(*jac)]
    for i in (0, 1):
        diagonal = columns[i][i].scale(det.sign())
        off = columns[1-i][i]
        assert (diagonal.a - upper_abs(off)) * DELTA > upper_abs(residual[i]) * S
    return theta, points


def strict_between(x, lower, upper, denominator=1000):
    assert lower * S < denominator * x.a <= denominator * x.b < upper * S


def check_shape(a_int, theta_int, boxes):
    a0 = ONE.scale(a_int, 10**12)
    theta0 = ONE.scale(theta_int, 10**12)
    theta, (y, z, w) = certify_zero(a0, theta0)
    assert 0 < theta.a < theta.b < PI.a
    my, mz, mw = norm(y), norm(z), norm(w)
    # Parameters are -1, -|Y|, |Z|, |W|. Also fix the larger modulus
    # in every pair, for the lift check below.
    assert 0 < mz.a <= mz.b < mw.a <= mw.b < my.a <= my.b < S

    # For s<t the continuous lift of arg(gamma(t)-gamma(s)) is
    # -k log max(|s|,|t|) plus arg(1 - smaller_point/larger_point).
    # Indeed the dominant term is -gamma(s) if |s|>|t| and gamma(t)
    # otherwise. At equal moduli the two points are antipodal and both
    # corrections vanish. Each correction has magnitude < pi/2.
    # The XW reference is zero. The calculated differences of reference
    # angles must be within pi of the target. Thus the full errors are
    # multiples of 2*pi strictly between -2*pi and 2*pi, necessarily zero.
    y_ref = -(HALF_K * log(my))
    w_ref = -(HALF_K * log(mw))
    targets = (-theta, -theta.scale(1, 2), ZERO, (PI-theta).scale(1, 2), PI-theta)
    for ref, target in zip((ZERO, ZERO, y_ref, y_ref, w_ref), targets):
        assert upper_abs(ref - target) < PI.a

    side_sq = norm(add(w, ONE_Z))
    c, s = cis(theta.scale(1, 2))
    ratio = s * c.inv()  # |WY|/|XZ|=tan(theta/2)
    for value, (low, high) in zip((side_sq, ratio), boxes):
        strict_between(value, low, high)
    return ratio


def test_matching_spiral_rhombi():
    high = check_shape(204148856444, 1640175167830, ((1214, 1216), (1071, 1073)))
    low = check_shape(339795325810, 1463228307362, ((85, 86), (897, 899)))
    assert low.b < S < high.a


def signed_radius(m, sign):
    """Signed square root of a strictly positive interval."""
    from math import isqrt

    assert m.a > 0
    return R(isqrt(S * m.a), isqrt(S * m.b) + 1).scale(sign)


def count_ray_hits(b, c):
    """C=W on the unit-radius-normalized ABC triangle, A=X=-1, B=Y.

    Search Z=W-ir(W-X), r>1.  Any Z between Y and W in parameter has
    modulus <=1, so r <= 2/|W-X| < 8.  At nonzero Z with Im phase(Z)=0,
    the real part of phase(Z) is *exactly* its signed parameter.
    """
    y = signed_radius(b[0], b[1])
    w = signed_radius(c[0], c[1])
    W = mul((signed_radius(c[0], 1), ZERO), cis(c[2]))
    direction = mul(MINUS_I, add(W, ONE_Z))
    assert norm(direction).a * 16 > S

    def point(r):
        return add(W, mul((r, ZERO), direction))

    def endpoint(v):
        return phase(point(R(v)), 1)[1].sign()

    stack = [R(S, 8*S)]
    hits = []
    while stack:
        r = stack.pop()
        z = point(r)
        mz = norm(z)
        if mz.a > S:
            continue
        # If Y,W are on a single arm, both nonzero radii bound |Z|
        # from below. Otherwise the interval proof must exclude Z=0.
        if (y.a > 0 and mz.b < b[0].a) or (w.b < 0 and mz.b < c[0].a):
            continue
        if mz.a > 0:
            real, imag = phase(z, 1)
            if imag.sign() or real.b < y.a or real.a > w.b:
                continue
            derivative = phase_derivative(z, direction)
            if derivative.sign():
                test = endpoint(r.a) * endpoint(r.b)
                if test > 0:
                    continue
                if test < 0 and y.b < real.a and real.b < w.a:
                    # XZ, YZ, ZW target angles are respectively
                    # -atan(r), -atan(r-1), pi/2. XZ has reference 0,
                    # YZ has reference <= -k log|Y|, ZW reference
                    # <= -k log|Z|. The signs below force all three
                    # reference errors into (-pi,pi). See check_shape.
                    if (r.a > S and (-(HALF_K * log(b[0]))).b * 2 < PI.a
                            and (-(HALF_K * log(mz))).b * 2 < 3*PI.a):
                        hits.append((r, real, derivative.sign()))
                        continue
        assert r.b - r.a > S // 10**9, (r.a, r.b, mz.a, mz.b)
        mid = (r.a + r.b) // 2
        stack.extend([R(mid, r.b), R(r.a, mid)])
    return hits


def test_local_canonical_degree():
    """Count all canonical contacts on the shifted fourth-point ray.

    The triangle enumeration is the same one used in test_spiral_degrees.
    Normalizing by the larger endpoint radius puts max(|X|,|W|)=1,
    so the XW reference is zero.  The XY target angle is -pi/2.
    Larger reference error than pi excludes that lift since the two
    chord corrections differ by less than pi.  For accepted triangles
    verify the YW target pi/4 and then count ordered ray hits.
    """
    from test_spiral_degrees import roots

    rejected = 0
    rows = []
    for _, order, inside, _, _, a, b, c, _ in roots(5, 1):
        if order != 0:
            continue
        assert inside
        if a[0].b < S:
            assert c[0].a == c[0].b == S
            # Both |X| and |Y| have -k log(radius) > pi/2.
            assert (-(HALF_K * log(a[0]))).a * 2 > PI.b
            assert (-(HALF_K * log(b[0]))).a * 2 > PI.b
            rejected += 1
            continue
        assert a[1] == -1 and a[0].a == a[0].b == S
        assert 0 < b[0].a <= b[0].b < S and 0 < c[0].a <= c[0].b < S
        assert min((-(HALF_K * log(b[0]))).b, (-(HALF_K * log(c[0]))).b) * 4 < 5*PI.a
        rows.append(len(count_ray_hits(b, c)))
    assert rejected == 16
    assert rows == [2, 1, 0, 0, 1, 1]
    assert sum(rows) == 5


if __name__ == "__main__":
    test_matching_spiral_rhombi()
    print("Both ordered spiral rhombi certified, with canonical lifts and opposite signs.")
    test_local_canonical_degree()
    print("Canonical ABC ray counts 2, 1, 0, 0, 1, 1. Total five transverse hits.")
