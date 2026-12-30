"""Finite checks of the analytic block in docs/nested-quadrant.md."""
from cmath import exp, phase
from math import cos, degrees, isclose, radians, sin, tan


def block(t):
    u = exp(1j * t)
    q, c = 2*u, -16+1j
    a = c-1j*(q-c)
    return a, a+q-c, c, (a+q)/2, u, q


def det(a, b):
    return (a.conjugate()*b).imag


def residual(b, c, x):
    # The signed distance near the apex uses the inside of its circle.
    B = block(b)[1]
    C = -16+1j+(-1+2j)*c
    X = block(x)[3]
    A = ((1-1j)*B+(1+1j)*C)/2
    Q = B+C-A
    return 2-abs(A+17+15j), abs(B-C)/2**0.5, det(Q-A, X-A)


def derivative(t, k):
    z = [t, 0, t]
    h = 1e-6
    z[k] += h
    right = residual(*z)
    z[k] -= 2*h
    left = residual(*z)
    return [(a-b)/(2*h) for a, b in zip(right, left)]


def test_local_degree():
    for n in range(91):
        t = radians(n)
        a, b, c, x, w, q = block(t)
        assert abs(c-a-1j*(b-a)) < 1e-12
        assert abs(b+c-a-q) < 1e-12
        assert abs(2*x-a-q) < 1e-12 and q == 2*w
        assert abs(q-c) >= 16
        fb, sb, _ = derivative(t, 0)
        fc, sc, _ = derivative(t, 1)
        fx, sx, hx = derivative(t, 2)
        assert fx == sx == 0
        jac = (fb*sc-fc*sb)*hx
        T = 32*sin(t)+2*cos(t)
        assert jac > 0
        assert isclose(jac, (cos(t)+3*sin(t))*T*T/(2*abs(q-c)), rel_tol=2e-7)


def turn(path, observer):
    return degrees(sum(phase((q-observer)/(p-observer))
                       for p, q in zip(path, path[1:])))


def test_readings_and_retreat():
    def arc(k, start, end):
        step = 1 if start < end else -1
        return [block(radians(j))[k] for j in range(start, end+step, step)]

    L = 2**16
    M, left = L*L, L-L*L
    foot = left+L+8j
    center = left+L+2j*L*tan(radians(10))
    assert abs(center-foot) < L/2
    retreat = [-13-20j, -20-20j, -20+4j, -2+4j, 0, -1+6j, -24+6j,
               left, left+8j, foot]
    for z in retreat:
        # Avoid cancellation when the displaced radii almost coincide.
        assert 2*M*z.real+abs(z)**2 <= 0
        assert abs(z-center) >= abs(foot-center)
    route = retreat+[-.1+8j, -.1+1j]+arc(4, 90, 0)+[1-1j, 4-1j]
    for n in range(0, 91, 5):
        a, b, c, x, w, q = block(radians(n))
        aq = arc(0, n, 91)+route+[4+1j*q.imag, q]
        for observer, expected in [(b, -90), (c, -270), (x, -180)]:
            assert isclose(turn(aq, observer), expected, abs_tol=1e-6)
        bc = arc(1, n, 91)+arc(3, -1, 91)+[-15-1j, c, b]
        ca = [c, -17+3j]+arc(0, -1, n)+[c]
        for loop, opposite in [(bc, a), (ca, b)]:
            for observer in [opposite, q]:
                assert abs(turn(loop, observer)) < 1e-7
        if n == 90:  # The test path starts its radial leg at this very observer.
            continue
        oq = route[route.index(0):route.index(block(radians(90))[4])+1]+arc(5, 90, n)
        assert isclose(turn(oq, w), -180, abs_tol=1e-6)
