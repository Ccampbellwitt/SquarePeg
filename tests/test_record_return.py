"""Regression checks for the observer proof, without a continuation assumption."""
from cmath import phase
from itertools import combinations
from math import atan, degrees, isclose


def det(u, v):
    return (u.conjugate() * v).imag


def turn(observer, arc):
    vectors = [x - observer for x in arc]
    assert all(vectors)
    assert all(det(u, v) or (u.conjugate() * v).real > 0
               for u, v in zip(vectors, vectors[1:]))
    return sum(degrees(phase(v / u)) for u, v in zip(vectors, vectors[1:]))


def meets(a, b, c, d):
    if any(max(x(a), x(b)) < min(x(c), x(d)) or
           max(x(c), x(d)) < min(x(a), x(b))
           for x in (lambda z: z.real, lambda z: z.imag)):
        return False
    return (det(b-a, c-a) * det(b-a, d-a) <= 0 and
            det(d-c, a-c) * det(d-c, b-c) <= 0)


def test_one_record():
    b, x, c, a, y, q = -1-3j, -2, -1+3j, -4, 0, 2
    bc = [b, x, c]
    ca = [c, a]
    ay = [a, -4+6j, -0.5+6j, y]
    ab = ay + [-4j, 4-4j, 4+8j, -6+8j, -6-6j, -1-6j, b]
    poly = bc + ca[1:] + ab[1:]
    edges = list(zip(poly, poly[1:]))
    for i, j in combinations(range(len(edges)), 2):
        if j-i not in (1, len(edges)-1):
            assert not meets(*edges[i], *edges[j])
    assert isclose(turn(q, poly), 360)
    assert c-a == 1j*(b-a) and q == b+c-a
    assert x == a+(q-a)/3 and y == a+2*(q-a)/3
    assert all(z.real < 0 for z in bc + ay[:-1])
    for arc, opposite, target in [(ab, c, 360), (bc, a, 0), (ca, b, 0)]:
        loop = arc + [arc[0]]
        assert abs(turn(opposite, loop)) < 1e-9
        assert abs(turn(q, loop)-target) < 1e-9
    eta = degrees(atan(2))
    p = 135-eta
    assert isclose(turn(c, ay), eta-360)
    assert isclose(turn(b, ay), -eta)
    assert isclose(turn(y, bc), -2*p)
    assert isclose(turn(y, ca), p)
    # The ray from Y beyond C meets the horizontal edge of A to Y.
    t = 2*c-y
    assert meets(t, t, ay[1], ay[2])
    assert isclose(turn(y, ay[:2]+[t]), -p)


def test_variation_and_clearance():
    for t in range(1, 51):
        for r in range(1, 51):
            eta = degrees(atan(t/r))
            p = 135-eta
            assert isclose(p, 45+degrees(atan(r/t)))
            for v in (-1, -0.5, 0, 0.5, 1):
                u = 1+1j*v
                b = ((r-t)-1j*(r+t))*u/2
                c = ((r-t)+1j*(r+t))*u/2
                assert isclose(abs(b), abs(c))
                excess = abs(b-c)**2 - 2*abs(b)**2
                assert isclose(excess, 2*t*r*abs(u)**2)
                assert (max(b.real, c.real) < 0) == (abs(v)*(r+t) < t-r)


def test_merged_angle_lists():
    # Four ordered values and a second ordered pair which can share endpoints.
    # For each interleaving the sum is piecewise linear in the free offset.
    # Test every breakpoint, including all permitted coincidences.
    patterns = set()
    for p in (45, 46, 53, 60, 89, 90, 91, 120, 134, 135):
        fixed = [2*p, 0, p, 0]
        offsets = {value-delta for value in fixed for delta in (0, 90)}
        for length in (4, 5, 6):
            for slots in combinations(range(length), 4):
                for pair in combinations(range(length), 2):
                    if len(set(slots + pair)) != length:
                        continue
                    for offset in offsets:
                        marks = dict(zip(slots, fixed))
                        if any(k in marks and marks[k] != value
                               for k, value in zip(pair, (offset, offset+90))):
                            continue
                        marks.update(zip(pair, (offset, offset+90)))
                        variation = max(
                            sum(abs(marks[j]-marks[i]) for i, j in zip(sub, sub[1:]))
                            for sub in combinations(range(length), min(length, 5))
                        )
                        assert variation >= max(4*p, 180+2*p)
                        patterns.add((length, slots, pair))
    # With six distinct positions all 15 interleavings must occur.
    assert sum(n == 6 for n, _, _ in patterns) == 15
    assert {n for n, _, _ in patterns} == {4, 5, 6}


def test_strip_margins():
    from cmath import exp
    from math import cos, expm1, radians, sin

    def direction(a):
        return exp(1j*radians(a))

    h = 1e-6
    assert (-expm1(-h/2))**2 > 12*exp(-64).real
    for a in (10, 75):
        d = abs(1-.95*direction(a))
        assert abs(1-.95*direction(a-1)) < d-.013
        assert abs(1-.95*direction(a+1)) > d+.013
        gap = degrees(atan(.949*sin(radians(a-1))/(1-.949*cos(radians(a+1)))))
        assert gap > 49
        assert -2*d*d*cos(radians(98)) > .008
        r = 1/(cos(radians(a))+sin(radians(a)))
        assert abs(1+1j*(r*direction(a)-1)-r*direction(-a)) < 1e-14
        assert r*radians(.25)+.0001 < .004 < r*sin(radians(1))
        signs = []
        for sign in (-1, 1):
            v = 1+1j*(r*direction(a+sign*.25)-1)
            residual = abs(v)**2-r*r
            assert abs(residual) > .005
            signs.append(residual)
        assert signs[0]*signs[1] < 0
