"""Exact arithmetic for Degree.md sections 5 and 6. Optional winding diagnostic."""
from fractions import Fraction as F
from sys import argv
def bump(x):
    return max(0,1-abs((x+180)%360-180))
def radius(x):
    return 1+F(3,2)*(bump(x-45)+bump(x-F('90.05')))
alpha=F('0.025')
a,b,c,d=[radius(alpha+45*j) for j in range(4)]
assert a==d==1 and b==c==1+F(3,2)*F('.975')
assert (b-1)**2>2
assert [radius(20+90*j) for j in range(4)]==[1]*4
print('Final radii at the symmetry offset', *[str(i) for i in (a,b,c,d)])
print('Unit square directions checked at 20, 110, 200, 290 degrees.')
def mul(x,y):
    a,b=x
    c,d=y
    return a*c+2*b*d,a*d+b*c
def det(a,b,c,d):
    x,y=mul(a,d)
    u,v=mul(b,c)
    return x-u,y-v
z,o,n,h=(0,0),(1,0),(-1,0),(0,-1)
dets=[det(*row) for row in [(z,o,o,z),(h,o,o,h),(n,z,h,o),(o,h,z,n)]]
assert dets==[n,o,n,n]
print('Residual determinants in (B,C)', *[x for x,y in dets])
assert radius(45+F('0.2'))==F('2.2') and F('2.2')**2<5
assert F('2.236')**2<5
bound=F(5,2)-F('2.236')+F(5,2)*F(22,7)/450
assert bound<F('.282') and F('.282')**2<F(1,10)
print('Rational diameter upper bound',bound,'< 0.282 < 1/sqrt(10)')
if '--sample' in argv:
    import cmath,math
    def R(x):
        return 1+1.5*(bump(x-45)+bump(x-90.05))
    def Z(x):
        return R(x)*cmath.exp(1j*math.radians(x))
    def rho(w):
        return 1-abs(w)+min(1,2*abs(w))*(R(math.degrees(cmath.phase(w)))-1)
    def residual(x,angle):
        u,v=Z(x),Z(x+angle)
        shift=1j*(v-u)
        return complex(rho(u+shift),rho(v+shift))
    for angle in (45,225):
        N=144000
        values=[residual(i*360/N,angle) for i in range(N)]
        w=math.fsum(cmath.phase(y/x) for x,y in zip(values,values[1:]+values[:1]))/(2*math.pi)
        print('Diagnostic only, angle %d, winding %.6f, sampled minimum %.6f' %
              (angle,w,min(map(abs,values))))
