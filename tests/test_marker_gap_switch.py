"""Outward intervals for local gap switches with fixed marker labels."""
from math import isqrt
from spiral_intervals import R,S,ONE,PI,LOG2,radius,cis,phase,mul,add,norm,log
from test_quarter_rise import angle

ZERO=R(0)
HALF=ONE.scale(1,2)

def geom(t,arms,opening):
    ja,jb,jc=arms
    d=PI.scale(opening,180)
    C=cis(d if jc<0 else ZERO)
    B=mul((radius(t),ZERO),cis(-(PI*t)+(d if jb<0 else ZERO)))
    U,V=mul((HALF,HALF),C),mul((HALF,-HALF),B)
    A=add(U,V)
    Q=add(add(B,C),(-A[0],-A[1]))
    return (A,B,C,Q),V[1]*U[0]-V[0]*U[1]

def turn(v):
    k=(v.a+180*S)//(360*S)
    assert (360*k-180)*S<v.a<=v.b<(360*k+180)*S
    return k

def radial(r,j):
    return R(isqrt(r.a*S),isqrt(r.b*S)+1).scale(j)

def check(opening,lo,hi,arms,middle,signs,deriv,marker=None):
    t=R(lo*S//10**8,hi*S//10**8)
    ja,jb,jc=arms
    d=PI.scale(opening,180)
    def ray(t):
        P,_=geom(t,arms,opening)
        return mul(phase(P[0],-1),cis(-d if ja<0 else ZERO))
    assert [ray(R(z))[1].sign() for z in (t.a,t.b)]==signs
    assert ray(t)[0].a>0
    P,cross=geom(t,arms,opening)
    assert cross.sign()==deriv
    rad2=[norm(z) for z in P]
    assert min(r.a for r in rad2)>0
    a,b,c=[radial(r,j) for r,j in zip(rad2,arms)]
    if middle==1:
        assert c.b<b.a and b.b<a.a
    else:
        assert middle==0 and b.b<a.a and a.b<c.a
    theta=[(log(r)*LOG2.inv()).scale(180)+ONE.scale(opening if j<0 else 0)
           for r,j in zip(rad2,arms)]
    ph=angle(mul(phase(P[3],-1),cis(-d.scale(1,2))))+ONE.scale(opening,2)
    assert 0<ph.a<=ph.b<opening*S
    thetaQ=ph+(log(rad2[3])*LOG2.inv()).scale(180)
    def ref(T,V):
        if rad2[V].a>rad2[T].b:
            return theta[V]
        assert rad2[V].b<rad2[T].a
        return theta[T]+ONE.scale(180*arms[T])
    n=[]
    for T in range(3):
        V,W=(T+1)%3,(T+2)%3
        n.append(turn(-(ref(T,W)-ref(T,V)-ONE.scale(90 if T==0 else 45))))
    assert n==[0,1,0]
    def refQ(V):
        if rad2[V].a>rad2[3].b:
            return theta[V]+ONE.scale(360 if arms[V]>0 else 0)
        assert rad2[V].b<rad2[3].a
        return thetaQ+ONE.scale(180)
    q=[0,0,0]
    for T in range(3):
        if T==middle:
            continue
        V,W=(T+1)%3,(T+2)%3
        q[T]=turn(-(refQ(W)-refQ(V)-ONE.scale(-90 if T==0 else 45)))
    q[middle]=1-sum(q)
    assert q==[0,1,0]
    assert [1-(n[0]-q[0]),-(n[1]-q[1]),-(n[2]-q[2])]==[1,0,0]
    if marker is not None:
        l=R(marker[0]*S//10000,marker[1]*S//10000)
        assert l.a>ONE.scale(3,5).b and l.b<S
        A,_,_,Q=P
        def X(v):
            return add(A,((Q[0]-A[0])*v,(Q[1]-A[1])*v))
        def hit(v):
            return mul(phase(X(v),-1),cis(-d))
        assert hit(R(l.a))[1].sign()==1 and hit(R(l.b))[1].sign()==-1
        assert hit(l)[0].a>0
        x2=norm(X(l))
        x=radial(x2,-1)
        assert x.b<b.a
        if middle==1:
            assert c.b<x.a
        else:
            assert rad2[0].b<S and rad2[3].b<S
        assert rad2[1].b<rad2[3].a
        assert turn(ref(1,0)-thetaQ-ONE.scale(90))==-1
        assert rad2[0].b<x2.a and x2.b<rad2[3].a
        thetaX=(log(x2)*LOG2.inv()).scale(180)+ONE.scale(opening)
        assert turn(thetaX-ONE.scale(360)-thetaQ)==-1

def test_marker_gap_switch():
    check(144,80802017,80802019,(-1,-1,-1),1,[1,-1],1)
    check(144,310308434,310308436,(1,-1,1),0,[-1,1],-1)
    check(180,26876028,26876030,(-1,-1,-1),1,[-1,1],-1,(6070,6072))
    check(180,332024761,332024763,(1,-1,1),0,[-1,1],-1,(6517,6519))

if __name__=="__main__":
    test_marker_gap_switch()
