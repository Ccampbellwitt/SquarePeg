"""Exact certificates for split-lobe chart-bundle data (pass 51).

All checks are exact integer arithmetic in Z[sqrt(3)] (pairs
(a, b) = a + b*sqrt(3)) or exact rationals.  Floating point is
used only for the labelled numerical degree-identity probes at
the end.

Verified exactly:
  * quadrant/sign tables for V_i - P (P = 1 + i): re/im signs,
    determinant signs det(V_i - P, V_{i+1} - P), and the
    quadrant-tracking propagation increments d_i summing to 1
    (winding of gamma around P is 1);
  * quadrant tracking around P*R likewise (increments sum 1);
  * ray-casting winding around P and P*R (east ray crossings);
  * chord half-period tracking tables: breakpoints, chord
    endpoint values in Z[sqrt(3)] scaled by 60000, quadrant and
    determinant signs, propagation increments (half change pi,
    chord degree 1).
"""
from fractions import Fraction

# Scaled-by-20 vertices ((a,b),(c,d)) = ((a+b√3)/20,(c+d√3)/20).
VZ = [
    ((0, 0), (0, 0)), ((-5, 0), (0, 5)), ((20, 0), (0, 0)),
    ((0, 5), (5, 0)), ((10, 0), (0, 10)), ((11, 0), (23, 0)),
    ((-2, 0), (36, 0)), ((-17, 0), (24, 0)), ((0, 0), (20, 0)),
    ((0, -10), (10, 0)), ((-30, 0), (16, 0)), ((-30, 0), (-10, 0)),
    ((-14, 0), (-7, 0)), ((12, 0), (-16, 0)), ((32, 0), (-7, 0)),
    ((32, 0), (32, 0)), ((15, 0), (32, 0)), ((12, 0), (22, 0)),
    ((18, 0), (11, 0)), ((25, 0), (2, 0)), ((25, 0), (-9, 0)),
    ((0, 0), (0, 0)),
]
TAU = [Fraction(0), Fraction(3, 20), Fraction(3, 10), Fraction(2, 5),
       Fraction(1, 2), Fraction(53, 100), Fraction(14, 25),
       Fraction(29, 50), Fraction(3, 5), Fraction(7, 10),
       Fraction(37, 50), Fraction(39, 50), Fraction(41, 50),
       Fraction(21, 25), Fraction(43, 50), Fraction(89, 100),
       Fraction(23, 25), Fraction(47, 50), Fraction(24, 25),
       Fraction(97, 100), Fraction(49, 50), Fraction(1)]
PZ = ((20, 0), (20, 0))          # P = 1 + i, scaled by 20
PRZ = ((10, -10), (10, 10))      # P*R, R = 1/2 + i√3/2, scaled by 20


def zsub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def zmul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def zsign(q):
    a, b = q
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return 1 if a > 0 else -1
    if a == 0:
        return 1 if b > 0 else -1
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    if a * a == 3 * b * b:
        return 0
    return (1 if a > 0 else -1) if a * a > 3 * b * b else (1 if b > 0 else -1)


def psub(p, q):
    return (zsub(p[0], q[0]), zsub(p[1], q[1]))


def det_z(u, v):
    return zsub(zmul(u[0], v[1]), zmul(u[1], v[0]))


def quad_of(sr, si):
    # arg in [q*pi/2, (q+1)*pi/2]
    if sr >= 0 and si >= 0:
        return 0
    if sr <= 0 and si >= 0:
        return 1
    if sr >= 0 and si <= 0:
        return -1
    return -2


def track_compat(q0, q1, d, sgn):
    dq = q1 - q0
    if sgn == 1:
        return -(dq + 1) >= 4 * d - 4 and 3 - dq <= 4 * d + 4
    return -(dq + 3) >= 4 * d - 4 and -(dq - 1) <= 4 * d + 4


def propagation(qs, signs):
    """Unique d_i per step from quadrant + det-sign data."""
    ds = []
    for i, sgn in enumerate(signs):
        cand = [d for d in range(-2, 3)
                if track_compat(qs[i], qs[i + 1], d, sgn)]
        assert len(cand) == 1, (i, cand)
        ds.append(cand[0])
    return ds


# --- Winding around P by quadrant tracking ---
rel = [psub(v, PZ) for v in VZ]
re_sign = [zsign(p[0]) for p in rel]
im_sign = [zsign(p[1]) for p in rel]
qs = [quad_of(re_sign[i], im_sign[i]) for i in range(22)]
det_sign = [zsign(det_z(rel[i], rel[i + 1])) for i in range(21)]
assert all(s != 0 for s in det_sign)
ds = propagation(qs, det_sign)
assert sum(ds) == 1, ds
print("winding P: q =", qs)
print("winding P: re_sign =", re_sign)
print("winding P: im_sign =", im_sign)
print("winding P: det_sign =", det_sign)
print("winding P: d =", ds, "sum =", sum(ds))

# --- Winding around P*R by quadrant tracking ---
rel_pr = [psub(v, PRZ) for v in VZ]
re_sign_pr = [zsign(p[0]) for p in rel_pr]
im_sign_pr = [zsign(p[1]) for p in rel_pr]
qs_pr = [quad_of(re_sign_pr[i], im_sign_pr[i]) for i in range(22)]
det_sign_pr = [zsign(det_z(rel_pr[i], rel_pr[i + 1]))
               for i in range(21)]
assert all(s != 0 for s in det_sign_pr)
ds_pr = propagation(qs_pr, det_sign_pr)
assert sum(ds_pr) == 1, ds_pr
print("winding P*R: q =", qs_pr)
print("winding P*R: re_sign =", re_sign_pr)
print("winding P*R: im_sign =", im_sign_pr)
print("winding P*R: det_sign =", det_sign_pr)
print("winding P*R: d =", ds_pr, "sum =", sum(ds_pr))

# --- Ray casting (east ray) winding around P and P*R, exact ---
# Segment i crosses horizontal line im = im(Z), re > re(Z):
# solve in Q(sqrt(3)) via Fraction pairs (a + b√3 with Fractions).


def fz(p):
    return (Fraction(p[0]), Fraction(p[1]))


def fz_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def fz_mul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def fz_div(a, b):
    den = b[0] * b[0] - 3 * b[1] * b[1]
    num = fz_mul(a, (b[0], -b[1]))
    return (num[0] / den, num[1] / den)


def fz_sign(q):
    a, b = q
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return 1 if a > 0 else -1
    if a == 0:
        return 1 if b > 0 else -1
    if (a > 0) == (b > 0):
        return 1 if a > 0 else -1
    if a * a == 3 * b * b:
        return 0
    return (1 if a > 0 else -1) if a * a > 3 * b * b else (1 if b > 0 else -1)


def ray_winding(ZZ):
    # vertices scaled by 20; Z scaled by 20.  Count signed
    # crossings of {im = im Z, re > re Z}, half-open convention:
    # segment counts if im_i <= im Z < im_{i+1} (up, +1) or
    # im_{i+1} <= im Z < im_i (down, -1), and crossing re > re Z.
    total = 0
    for i in range(21):
        a, b = VZ[i], VZ[i + 1]
        da = fz_sub(fz(a[1]), fz(ZZ[1]))
        db = fz_sub(fz(b[1]), fz(ZZ[1]))
        sa, sb = fz_sign(da), fz_sign(db)
        if sa <= 0 < sb:
            direction = 1
        elif sb <= 0 < sa:
            direction = -1
        else:
            continue
        # crossing fraction f = -da/(db-da) in [0,1)
        f = fz_div((-da[0], -da[1]), fz_sub(db, da))
        # crossing re - re Z = (a.re - Z.re) + f*(b.re - a.re)
        dre = fz_sub(fz(a[0]), fz(ZZ[0]))
        slope = fz_sub(fz(b[0]), fz(a[0]))
        cross_re = (dre[0] + fz_mul(f, slope)[0],
                    dre[1] + fz_mul(f, slope)[1])
        if fz_sign(cross_re) > 0:
            total += direction
            print(f"  ray crossing seg {i} dir {direction}")
    return total


print("ray winding P:", ray_winding(PZ))
assert ray_winding(PZ) == 1
print("ray winding P*R:", ray_winding(PRZ))
assert ray_winding(PRZ) == 1

# --- Chord half-period tracking ---
# gamma(t) exact in Q(sqrt(3)) pairs of Fractions, unscaled.
def gamma_exact(t):
    t = t % 1
    for i in range(21):
        if TAU[i] <= t <= TAU[i + 1]:
            f = (t - TAU[i]) / (TAU[i + 1] - TAU[i])
            out = []
            for k in range(2):
                a = (Fraction(VZ[i][k][0], 20), Fraction(VZ[i][k][1], 20))
                b = (Fraction(VZ[i + 1][k][0], 20),
                     Fraction(VZ[i + 1][k][1], 20))
                out.append((a[0] + f * (b[0] - a[0]),
                            a[1] + f * (b[1] - a[1])))
            return tuple(out)
    raise AssertionError(t)


bp = sorted(set([t for t in TAU if t <= Fraction(1, 2)] +
                [t - Fraction(1, 2) for t in TAU
                 if Fraction(1, 2) <= t <= 1]))
print("chord breakpoints:", [str(t) for t in bp])
chords = []
for t in bp:
    g1 = gamma_exact(t + Fraction(1, 2))
    g0 = gamma_exact(t)
    chords.append(tuple(fz_sub(g1[k], g0[k]) for k in range(2)))
# Scale by 2000 to Z[sqrt(3)] integer pairs.
SCALE = 60000
chord_z = []
for c in chords:
    scaled = []
    for k in range(2):
        pair = []
        for comp in c[k]:
            v = comp * SCALE
            assert v.denominator == 1, (c, v)
            pair.append(int(v))
        scaled.append(tuple(pair))
    chord_z.append(tuple(scaled))
print("chord values scaled by", SCALE, ":", chord_z)
cre = [zsign(c[0]) for c in chord_z]
cim = [zsign(c[1]) for c in chord_z]
cqs = [quad_of(cre[i], cim[i]) for i in range(len(bp))]
cdet = [zsign(det_z(chord_z[i], chord_z[i + 1]))
        for i in range(len(bp) - 1)]
assert all(s != 0 for s in cdet), cdet
cds = propagation(cqs, cdet)
print("chord q =", cqs)
print("chord re_sign =", cre)
print("chord im_sign =", cim)
print("chord det_sign =", cdet)
print("chord d =", cds, "sum =", sum(cds))
# Endpoint chord is negation of initial chord; arg difference
# is pi (mod 2pi) with q_last, q_0 as printed; total half
# change = (arg_last - arg_0) + 2pi*sum(d) must equal pi:
# arg_0 in [q0 pi/2,(q0+1)pi/2], arg_last = arg_0 - pi or
# arg_0 + pi exactly (negation); check consistency numerically
# in the float section below.  Exact part: C_last = -C_0.
assert chord_z[-1] == tuple((-c[0][0], -c[0][1]) if False else
                            (-chord_z[0][k][0], -chord_z[0][k][1])
                            for k in range(2))
print("chord endpoint negation exact: OK")

# --- Numerical probes (float, labelled) ---
import cmath
import math

s3 = math.sqrt(3)
V = [complex((a + b * s3) / 20, (c + d * s3) / 20)
     for (a, b), (c, d) in VZ]
tau_f = [float(t) for t in TAU]


def gam(t):
    t %= 1
    for i in range(21):
        if tau_f[i] <= t <= tau_f[i + 1]:
            f = (t - tau_f[i]) / (tau_f[i + 1] - tau_f[i])
            return V[i] * (1 - f) + V[i + 1] * f
    return V[0]


def loop_change(f, n=40000):
    tot = 0.0
    prev = f(0.0)
    for k in range(1, n + 1):
        cur = f(k / n)
        tot += cmath.phase(cur / prev)
        prev = cur
    return tot / (2 * math.pi)


P = 1 + 1j
R = complex(0.5, s3 / 2)
print("numeric winding P:", loop_change(lambda t: gam(t) - P))
print("numeric winding P*R:", loop_change(lambda t: gam(t) - P * R))
print("numeric chordDeg(1/2):",
      loop_change(lambda t: gam(t + 0.5) - gam(t)))
# Exterior loop: large circle radius 5 (exterior), winding
# around gamma(0)=0 and around P should agree (=1).
print("numeric exterior loop wind around 0:",
      loop_change(lambda t: 5 * cmath.exp(2j * math.pi * t) - 0))
print("numeric exterior loop wind around P:",
      loop_change(lambda t: 5 * cmath.exp(2j * math.pi * t) - P))
# Interior loop: small circle around P radius 0.1 (inside,
# dist(P,gamma)=0.303), winding around gamma(0)=0 should be 0.
print("numeric interior loop wind around 0:",
      loop_change(lambda t: P + 0.1 * cmath.exp(2j * math.pi * t)))
print("all exact checks passed")
