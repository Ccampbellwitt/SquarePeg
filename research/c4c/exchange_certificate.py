"""Exact rational C4-C endpoint-exchange certificates.

A witness is conditional on a positive continuous Jordan extension with
mesh modulus a (rho(s,t)<=1/N => |gamma(s)-gamma(t)|<=a), and K22-K23.
Failure to find a witness is NOT evidence of square-freeness.
"""
from collections import deque
from fractions import Fraction
from math import lcm


def _scaled(points, a):
    pts = [tuple(Fraction(v) for v in p) for p in points]
    a = Fraction(a)
    if a <= 0 or len(pts) < 4:
        raise ValueError('need >=4 samples and positive modulus')
    den = lcm(a.denominator, *(v.denominator for p in pts for v in p))
    # factor 2 permits integer midpoint and perpendicular completions
    return [tuple(int(2*den*v) for v in p) for p in pts], int(2*den*a)


def _completions(p, q):
    x,y = p; u,v = q
    return ((x+u-y+v)//2,(y+v+x-u)//2), ((x+u+y-v)//2,(y+v-x+u)//2)


def _classify(q, points, a, orientation):
    """+1/-1 if strict distance > 7a/4 and winding certifies sign; else 0."""
    # 7/4 > 1+1/sqrt(2). Compare 16*d^2 > 49*a^2.
    qx,qy=q; bound=49*a*a; w=0
    for (x,y),(u,v) in zip(points,points[1:]+points[:1]):
        dx,dy=u-x,v-y; px,py=qx-x,qy-y
        norm=dx*dx+dy*dy; dot=px*dx+py*dy; cross=dx*py-dy*px
        if norm == 0 or dot <= 0:
            if 16*(px*px+py*py)<=bound: return 0
        elif dot >= norm:
            if 16*((qx-u)**2+(qy-v)**2)<=bound: return 0
        elif 16*cross*cross<=bound*norm: return 0
        if y<=qy<v and cross>0: w+=1
        elif v<=qy<y and cross<0: w-=1
    return 1 if w==orientation else -1


def _neighbors(pair, n):
    i,j=pair
    for p in (((i+1)%n,j),((i-1)%n,j),(i,(j+1)%n),(i,(j-1)%n)):
        if p[0]!=p[1]: yield p


def _witness(flags,n,bit):
    # An edge is safe if either endpoint certifies the entire edge.
    seen=set()
    for start in flags:
        if start in seen or not flags[start]&bit: continue
        parents={start:None}; queue=deque([start]); seen.add(start)
        while queue:
            u=queue.popleft()
            for v in _neighbors(u,n):
                if v not in parents and (flags[u]|flags[v])&bit:
                    parents[v]=u; queue.append(v); seen.add(v)
        for u in parents:
            target=u[::-1]
            if target not in parents: continue
            def chain(v):
                out=[]
                while v is not None: out.append(v); v=parents[v]
                return out
            left=chain(u); right=chain(target)
            while len(left)>1 and len(right)>1 and left[-2]==right[-2]:
                left.pop(); right.pop()
            return left+right[-2::-1]
    return None


def certificates(points,a,orientation=1):
    """Return explicit exchange paths for both signs, if certified.

    Inputs may be rational strings, integers, or Fraction. Floats are
    interpreted as their exact binary values. No normalization is required.
    orientation=+1 (positive Jordan extension) or -1 (negative).
    """
    if orientation not in (-1,1): raise ValueError('orientation must be +/-1')
    pts,err=_scaled(points,a); n=len(pts); flags={}
    for i in range(n):
        for j in range(i+1,n):
            signs=[_classify(q,pts,err,orientation) for q in _completions(pts[i],pts[j])]
            mask=(1 if -1 in signs else 0)|(2 if 1 in signs else 0)
            flags[i,j]=flags[j,i]=mask
    exterior=_witness(flags,n,1); interior=_witness(flags,n,2)
    return {'exterior_exchange':exterior,'interior_exchange':interior,
            'reject':exterior is not None and interior is not None,
            'vertex_counts':{name:sum(bool(mask&bit) for mask in flags.values())
                             for name,bit in [('exterior',1),('interior',2)]}}


def verify_path(points,a,path,sign,orientation=1):
    if sign not in (-1,1) or orientation not in (-1,1): return False
    if not path or tuple(path[0])!=tuple(path[-1])[::-1]: return False
    pts,err=_scaled(points,a); n=len(pts)
    path=list(map(tuple,path))
    if any(not (0<=i<n and 0<=j<n and i!=j) for i,j in path): return False
    def safe(u): return any(_classify(q,pts,err,orientation)==sign for q in _completions(pts[u[0]],pts[u[1]]))
    return all(v in _neighbors(u,n) and (safe(u) or safe(v)) for u,v in zip(path,path[1:]))
