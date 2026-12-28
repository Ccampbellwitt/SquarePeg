"""Section 9. Exact check for cancellation at one fixed pair of depths."""
from fractions import Fraction as F

upper = [(F(x),F(y)) for x,y in [
    ('.8','.04'),('.89','.045'),('.91','.055'),('.99','.055'),
    ('1','.0525'),('1.01','.045'),('1.1','.055')]]
t, x = F(1), F('.9')
height = F('.05')
h = t-x
d = F('.01')

def f(z):
    for (l,a),(r,b) in zip(upper, upper[1:]):
        if l <= z <= r:
            return a+(b-a)*(z-l)/(r-l)
    raise ValueError("outside band")

def pqc(D):
    u,v = f(t-D),f(x-D)
    return height+u-h,h-v-height,D-u+v

def check():
    assert all(0 < y < z for z,y in upper)
    assert max(abs((b-a)/(r-l)) for (l,a),(r,b)
               in zip(upper,upper[1:])) == F(3,4)
    # Every stationary shift has absolute value <= h by Lipschitz.
    # On [-h,h] collect all breakpoints of C, including zero.
    cuts = sorted({-h,h,F(0),-d,d} | {a-z for z,_ in upper
                  for a in (x,t) if -h <= a-z <= h})
    for z in cuts:
        p,q,c = pqc(z)
        if z < -d:
            assert c < 0
        elif z > d:
            assert c > 0
        else:
            assert c == -F('.0025')*(1-abs(z)/d)
    # No flat segment of zeros. The signs prove the unique minimum is d.
    for z,w in zip(cuts,cuts[1:]):
        assert pqc(z)[2] != 0 or pqc(w)[2] != 0
    assert pqc(-d) == (-d/2,-d/2,0)
    assert pqc(d) == (d/2,d/2,0)
    assert pqc(0)[2] == -F(1,400)
    assert all(a+b == 0 for a,b in zip(pqc(-d),pqc(d)))
    print("Section 9 exact check passed. All affine endpoints follow.")
    for z in cuts:
        print("D =",z, "p, q, C =", *(str(v) for v in pqc(z)))

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    check()
