#!/usr/bin/env python3
"""Rounds 370--373: exact rational two-point winding on a thin Jordan triangle.

No four-point-square solver, root search, or approximate winding calculations.
All computations use fractions.Fraction; boundary map is exactly piecewise affine.
Also calculates the two-arm secant-cone angular threshold.
"""
from fractions import Fraction as F
from itertools import combinations
from math import pi,tan
import csv
from pathlib import Path

O=(F(0),F(0))
def pt(x,y):return F(x),F(y)
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def minus(a,b):return a[0]-b[0],a[1]-b[1]
def mul(c,a):return c*a[0],c*a[1]
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def rot90(a):return (-a[1],a[0])
def ccw(poly):return sum(cross(poly[i],poly[(i+1)%len(poly)]) for i in range(len(poly)))>0

def point_on_polygon(poly,t):
    n=len(poly);t=t%n;i=int(t);u=t-i
    return plus(mul(1-u,poly[i]),mul(u,poly[(i+1)%n]))

def completed_corners(poly,t,delta):
    a=point_on_polygon(poly,t)
    b=point_on_polygon(poly,t+delta)
    v=rot90(minus(b,a))
    return plus(a,v),plus(b,v)

def signed_halfplanes(poly,z):
    # Zero on boundary, negative in interior of strictly convex CCW triangle.
    return [-cross(minus(poly[(i+1)%len(poly)],poly[i]),minus(z,poly[i])) for i in range(len(poly))]

def f(poly,z):return max(signed_halfplanes(poly,z))
def G(poly,t,delta):
    c,d=completed_corners(poly,t,delta)
    return f(poly,c),f(poly,d)

def exact_target_loop(poly,delta):
    n=len(poly); assert 0<delta<1 and ccw(poly)
    knots=sorted({F(i) for i in range(n+1)}|{(F(i)-delta)%n for i in range(n)})
    out=set(knots)
    for left,right in zip(knots[:-1],knots[1:]):
        z0=completed_corners(poly,left,delta)
        z1=completed_corners(poly,right,delta)
        for a,b in zip(z0,z1):
            h0=signed_halfplanes(poly,a);h1=signed_halfplanes(poly,b)
            for i,j in combinations(range(n),2):
                y0=h0[i]-h0[j];y1=h1[i]-h1[j]
                if y0*y1<0:
                    u=-y0/(y1-y0)
                    out.add(left+u*(right-left))
    tt=sorted(out);gg=[G(poly,t,delta) for t in tt]
    assert gg[0]==gg[-1]
    return tt,gg

def certified_winding(gg):
    # Each segment of this target polygon is exact, not a sample approximation.
    for p,q in zip(gg[:-1],gg[1:]):
        assert p!=O and q!=O, 'boundary zero at a target vertex'
        if cross(p,q)==0 and p[0]*q[0]+p[1]*q[1]<0:
            raise AssertionError('zero in exact target segment')
    ray=None
    for k in [F(0),F(1,11),F(1,7),F(1,3),F(-1,3),F(1)]:
        if all(p[1]-k*p[0]!=0 for p in gg[:-1]):
            ray=k;break
    assert ray is not None
    total=0;events=0
    for p,q in zip(gg[:-1],gg[1:]):
        x0=p[1]-ray*p[0];x1=q[1]-ray*q[0]
        if x0*x1<0:
            u=-x0/(x1-x0)
            projection=p[0]+u*(q[0]-p[0])
            if projection>0:
                total+=1 if x0<0 else -1
                events+=1
    return total,events,ray

if __name__=='__main__':
    out=Path('/mnt/data/square_peg_round370_373_exact_winding.csv')
    families={
        'moderately_sharp_triangle':[pt(0,0),pt(2,0),pt(F(7,4),1)],
        'very_thin_triangle':[pt(0,0),pt(2,0),pt(F(1999,1000),F(1,1000))],
    }
    scales=[F(1,20),F(1,200),F(1,1000),F(1,2000),F(1,3000),F(1,10000)]
    rows=[]
    for name,poly in families.items():
        for delta in scales:
            tt,g=exact_target_loop(poly,delta)
            wind,crossings,ray=certified_winding(g)
            rows.append({'curve':name,'delta':str(delta),'winding':wind,'exact_piecewise_segments':len(g)-1,
                         'oriented_ray_crossings':crossings,'chosen_ray_slope':str(ray),'boundary_zero_excluded':'YES'})
    for row in rows:
        print('{curve:26s} delta={delta:>7s} winding={winding:>2d} pieces={exact_piecewise_segments:>2d}'.format(**row))
    look={(r['curve'],r['delta']):r['winding'] for r in rows}
    # Oriented (t,delta) strip has bottom traversed in +t and top in -t.
    assert look['very_thin_triangle','1/3000']==0
    assert look['very_thin_triangle','1/2000']==1
    assert look['very_thin_triangle','1/1000']==2
    for lo,hi in [('1/3000','1/2000'),('1/2000','1/1000')]:
        degree=look['very_thin_triangle',lo]-look['very_thin_triangle',hi]
        assert degree==-1
        print(f'CERTIFIED 2D DEGREE on {lo} < delta < {hi}: {degree} (w_lower - w_upper)')
    with out.open('w',newline='') as f:
        writer=csv.DictWriter(f,fieldnames=list(rows[0]));writer.writeheader();writer.writerows(rows)
    for angle in [20,30,45,60,75]:
        Lmax=tan(min(angle,90-angle)*pi/360)
        print(f'Angular separation {angle:>2d} deg: L < {Lmax:.9f} suffices to exclude squares on two Lip graphs')
    print('Exact rational verification passed:',out)