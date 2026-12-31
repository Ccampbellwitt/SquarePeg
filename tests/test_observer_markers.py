"""Exact local polygon checks for the three opposite-arc marker counts."""
from fractions import Fraction

A,B,C,Q=(0,0),(1,0),(0,1),(1,1)

def sub(a,b): return a[0]-b[0],a[1]-b[1]
def det(a,b): return a[0]*b[1]-a[1]*b[0]
def cross(a,b,p): return det(sub(b,a),sub(p,a))
def on(p,a,b):
    return cross(a,b,p)==0 and all(min(x,y)<=z<=max(x,y)
                                  for x,y,z in zip(a,b,p))
def edges(p): return list(zip(p,p[1:]+p[:1]))

def simple_positive(p):
    assert len(set(p))==len(p)
    assert sum(det(a,b) for a,b in edges(p))>0
    es=edges(p)
    for i,(a,b) in enumerate(es):
        for j,(c,d) in enumerate(es[i+1:],i+1):
            if j==i+1 or (i,j)==(0,len(p)-1): continue
            assert not any(on(q,x,y) for q,x,y in
                           [(a,c,d),(b,c,d),(c,a,b),(d,a,b)])
            assert not (cross(a,b,c)*cross(a,b,d)<0 and
                        cross(c,d,a)*cross(c,d,b)<0)

def winding(p,z):
    w=0
    for a,b in edges(p):
        assert not on(z,a,b)
        if a[1]<=z[1]<b[1] and cross(a,b,z)>0: w+=1
        if b[1]<=z[1]<a[1] and cross(a,b,z)<0: w-=1
    return w

def arc(p,start,stop,order):
    i=p.index(start)
    out=[start]
    while out[-1]!=stop:
        i=(i+order)%len(p)
        out.append(p[i])
    return out

def marker_count(r,t):
    """Oriented intersections of the arc r with the open segment TQ."""
    count,hits=0,[]
    v=sub(Q,t)
    assert not any(on(x,t,Q) for x in r)
    for a,b in zip(r,r[1:]):
        e=sub(b,a)
        d=det(v,e)
        if not d: continue
        p=sub(a,t)
        s,u=Fraction(det(p,e),d),Fraction(det(p,v),d)
        if 0<s<1 and 0<u<1:
            hits.append(s)
            count+=1 if d>0 else -1
    return count,hits

def check(p,expected):
    simple_positive(p)
    order=1 if B in arc(p,A,C,1) else -1
    q=winding(p,Q)
    n,w,m,hits=[],[],[],[]
    for t,a,b in [(A,B,C),(B,C,A),(C,A,B)]:
        r=arc(p,a,b,order)
        assert t not in r
        pos=r if order>0 else r[::-1]
        n.append(winding(pos,t))
        w.append(winding(pos,Q))
        k,points=marker_count(r,t)
        m.append(k)
        hits.append(points)
    assert sum(n)==(1-order)//2
    assert sum(w)==q
    assert m==[1+order*(n[0]-w[0]),order*(n[1]-w[1]),
               order*(n[2]-w[2])]
    assert sum(m)==(1-q if order>0 else q)
    assert (order,q,m,hits)==expected

def test_observer_marker_profiles():
    # Positive exterior: the diagonal is marked at its midpoint.
    check([A,B,C],(1,0,[1,0,0],[[Fraction(1,2)],[],[]]))
    # Reverse interior: only BQ is marked on the opposite arc.
    check([B,A,(5,3),C,(-3,3),(-7,-1),(-3,-5),(1,-1)],
          (-1,1,[0,1,0],[[],[Fraction(3,5)],[]]))
    # Positive interior: no marker on any of the three segments.
    check([A,B,(2,1),(1,2),C],(1,1,[0,0,0],[[],[],[]]))

if __name__=="__main__":
    test_observer_marker_profiles()
