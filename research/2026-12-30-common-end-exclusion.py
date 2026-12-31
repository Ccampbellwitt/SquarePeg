"""Outward interval exclusion of squares on two infinite spiral arms.
The analytic reductions are in docs/return-chord.md. No claims about the cap.
"""
from mpmath import iv
from fractions import Fraction
iv.dps=30
def I(a,b=None): return iv.mpf([str(a),str(b)]) if b is not None else iv.mpf(str(a))
# use dyadic endpoints exact
def Iv(a,b=None):
 def conv(x):
  return iv.mpf(x.numerator)/x.denominator
 return iv.mpf([conv(a).a,conv(b).b]) if b is not None else conv(a)
def arg(z): return iv.atan2(z.imag,z.real)
phi=I('1.8045'); k=-30
def V(t,j):return iv.exp(iv.mpc(1,k)*t+iv.mpc(0,j*phi))
def may(z):
 if abs(z).a<=0:return True
 p=arg(z)-k*iv.ln(abs(z))
 for phi0 in [I(0),phi]:
  n=(p-phi0)/(2*iv.pi)
  # avoid floating: exact integer ceiling floor via iv internals? choose all n from −100..100 logically bounds.
  if not (n.a> -200 and n.b<200): return True
  # mpmath internal endpoint is exact signed integer times power of two.
  def frac(z):
   sg,m,e,_=z
   return Fraction((-1 if sg else 1)*m)*(2**e if e>=0 else Fraction(1,2**(-e)))
  lo,hi=map(frac,n._mpi_)
  if -(-lo.numerator//lo.denominator)<=hi.numerator//hi.denominator:return True
 return False
def test(jc,ja):
 c=V(I(0),jc)
 # check central interval if ja==jc
 if ja==jc:
  t=I('-.0001','.0001');a=V(t,ja);b=iv.mpc(1,1)*a-iv.mpc(0,1)*c
  h=iv.mpc(1,1)*iv.mpc(1,k)*a/b
  deriv=h.imag-k*h.real
  print('central derivative',jc,deriv,flush=True)
  assert deriv.a>0 and deriv.b<10000
  assert I(1)<phi and I(1)<2*iv.pi-phi
  cuts=[(Fraction(-10),Fraction(-1,10000)),(Fraction(1,10000),Fraction(10))]
 else: cuts=[(Fraction(-10),Fraction(10))]
 n=0;maxdepth=0;bad=[]
 while cuts:
  l,u=cuts.pop();n+=1
  t=Iv(l,u);a=V(t,ja);b=iv.mpc(1,1)*a-iv.mpc(0,1)*c;q=b+c-a
  if not may(b) or not may(q):continue
  if u-l<Fraction(1,2**35):
   bad.append((float(l),float(u)));continue
  mid=(l+u)/2
  cuts.append((mid,u));cuts.append((l,mid))
 print(jc,ja,'cells',n,'bad',bad[:10],len(bad),flush=True)
 assert not bad
 return n
def tails():
 err=-31*iv.ln(1-iv.sqrt(2)*iv.exp(-10))
 assert err < I('.003')
 # The possible phase differences reduced to [0,2pi].
 for center in (3*iv.pi/2,iv.pi/4+15*iv.ln(2)-2*iv.pi):
  for target in (I(0),phi,2*iv.pi-phi,2*iv.pi):
   assert abs(center-target).a>I('.23')
 # A square containing zero would require two orthogonal marks
 # at the same positive radius, impossible for this phase.
 assert iv.pi/2<phi<3*iv.pi/2

if __name__=='__main__':
 tails()
 total=sum(test(jc,ja) for jc in (0,1) for ja in (0,1))
 print('Total interval cells:',total)
