"""Interval-arithmetic certificate for spiral phase enumeration.
Requires mpmath. Run: python research/spiral_phase_certificate.py
Checks the analytic reduction in PR #157; not a formal Lean proof of degree theory.
"""
import mpmath as mp
iv=mp.iv
iv.dps=45
I,C,pi=iv.mpf,iv.mpc,iv.pi

def sign(v):
    if v.a>0: return 1
    if v.b<0: return -1
    raise AssertionError(f'undetermined sign: {v}')

def inside(v,a,b):
    assert v.a>I(a) and v.b<I(b), (v,a,b)

def theta(x): return iv.atan2(1,x)
def A(x): return iv.log((1+x)/iv.sqrt(1+x*x))
def B(x): return iv.log(iv.sqrt(1+x*x)/(1-x))
def g(x): return theta(x)*B(x)-(pi+theta(x))*A(x)
lo,hi=I('0.704585269656920'),I('0.704585269656922')
assert sign(g(lo))==-1 and sign(g(hi))==1
x=I([lo.a,hi.b]);k=theta(x)/A(x)
inside(k,'2.884464481682878','2.884464481682901')
# Any root in the bracket supplies the same subsequent interval checks.
# Origin-vertex exceptions are +/-pi/(2log2)+4pi*n/log2.
assert k.a>(pi/(2*iv.log(2))).b and k.b<(7*pi/(2*iv.log(2))).a

MODELS=[('adj',C(1,-1),C(0,2),C(2),C(-1,1),-pi/4),
        ('opp',C(1,1),C(1,-1),C(1,-1),C(1,1),pi/2),
        ('tri',C(2),C(-1,-1),C(0),C(1,-1),pi/4)]

def phase(z): return iv.arg(z)-k*iv.log(abs(z))
def threshold(a,b): return iv.log(abs(b)/abs(a))
def term(a,b,s,large):
    u=iv.exp(C(s,k*s))
    return phase(a)+phase(1+b/(a*u)) if large else phase(b)+phase(1+a*u/b)

def F(model,s):
    kind,a,b,c,d,_=model
    def piece(a,b):
        t=threshold(a,b)
        if s.a>t.b: return term(a,b,s,True)
        if s.b<t.a: return term(a,b,s,False)
        raise AssertionError('evaluation at switch: use both formulas')
    p=piece(a,b)
    if c==0: return p-phase(d)
    q=piece(c,d)
    return p-q+(2*pi if kind=='adj' and s.b<threshold(c,d).a else 0)

expected={
 'adj': ([1,1,1,1,1,-1],[-1,1,1,1,1]),
 'opp': ([-1]*6,[1]*6),
 'tri': ([-1]*5,[1,-1,-1,-1,-1,-1]),
}
for model in MODELS:
    kind,a,b,c,d,off=model
    for j,(aa,bb) in enumerate(((a,b),(c,d))):
        if aa==0: continue
        s=threshold(aa,bb);u=iv.exp(C(s,k*s))
        assert (1+aa*u/bb).real.a>0
        jump=(term(aa,bb,s,True)-term(aa,bb,s,False))/(2*pi)
        expected_jump=-1 if kind=='adj' and j==1 else 0
        inside(jump,expected_jump-0.01,expected_jump+0.01)
    neg,pos=[],[]
    assert (6*k).b<18 and (8*pi-pi/2).a>18
    for n in range(-8,9):
        s=(off+n*pi)/k
        if s.a>6 or s.b<-6: continue
        assert s.a>-6 and s.b<6
        v=F(model,s)
        inside(v,-6,6)
        (neg if s.b<0 else pos).append(sign(v))
        print(kind,'critical',n, 'phase',float(v.mid))
    assert (neg,pos)==expected[kind]
    tails=[]
    for direction in [-1,1]:
        if direction<0:
            base=phase(b)-phase(d)+(2*pi if kind=='adj' else 0)
            ratios=[abs(a/b),abs(c/d)]
        else:
            base=phase(a)-phase(c if c!=0 else d)
            ratios=[abs(b/a),abs(d/c) if c!=0 else I(0)]
        t=[r*iv.exp(-6) for r in ratios]
        assert all(v.b<1 for v in t)
        err=sum((1+k)*v/(1-v) for v in t)
        enclosure=I([(base-err).a,(base+err).b])
        inside(enclosure,-6,6)
        tails.append(sign(enclosure))
    assert tails==([1,1] if kind=='adj' else ([-1,1] if kind=='opp' else [-1,-1]))
    assert sign(F(model,I(-6)))==tails[0]
    assert sign(F(model,I(6)))==tails[1]
    count=sum(a*b<0 for seq in [[tails[0]]+neg+[0],[0]+pos+[tails[1]]]
              for a,b in zip(seq,seq[1:]))
    assert count=={'adj':2,'opp':0,'tri':1}[kind]
    print(kind,'nontrivial roots:',count)

m2=2*theta(x)/pi
inside(m2,'0.6092448','0.6092450')
model=MODELS[2]
slo,shi=I('0.799951319'),I('0.799951321')
assert sign(F(model,slo))==1 and sign(F(model,shi))==-1
assert slo.a>(pi/(4*k)).b and shi.b<(5*pi/(4*k)).a
s=I([slo.a,shi.b]);u=iv.exp(C(s,k*s));center=(u-C(0,1))/(1-u)
q=(center-C(0,1))/(center+1)
delta=phase(q)+2*pi
assert delta.a>0 and delta.b<pi.a
m1=delta/pi
inside(m1,'0.5495830','0.5495833')
assert m1.b<I('0.58') and m2.a>I('0.58')
print('k:',k)
print('m1:',m1)
print('m2:',m2)
print('PASS: phase roots and separation intervals, conditional on analytic reduction.')
