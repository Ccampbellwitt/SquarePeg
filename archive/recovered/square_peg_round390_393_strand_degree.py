#!/usr/bin/env python3
"""Round 390-393: exact three-strand square-completion and degree identity.

No root enumeration. Winding is computed from boundary images, with independent
analytic endpoint degree formula. Uses SymPy for symbolic checks and NumPy for
an independently sampled, non-certified numerical winding diagnostic.
"""
import math
import csv
from pathlib import Path
import sympy as sp
import numpy as np

OUT = Path('/mnt/data')
x, u, h, eps = sp.symbols('x u h eps', real=True)
K = sp.Function('K')
a=sp.Matrix([x,0]); b=sp.Matrix([x+u,h]); w=b-a
J=sp.Matrix([[0,-1],[1,0]])
c=sp.simplify(a+J*w); d=sp.simplify(b+J*w)
assert c==sp.Matrix([x-h,u]) and d==sp.Matrix([x+u-h,h+u])
X=sp.simplify(c[1]-h)
Y=sp.simplify(d[1] - (2*h-eps*K(d[0])))
assert sp.simplify(X-(u-h))==0
assert sp.simplify(Y-(u-h+eps*K(x+u-h)))==0
jac=sp.factor(sp.det(sp.Matrix([[sp.diff(X,x), sp.diff(X,u)], [sp.diff(Y,x),sp.diff(Y,u)]])))
assert sp.simplify(jac+eps*sp.diff(K(x+u-h),x))==0
print('Corners: c=', list(c), 'd=',list(d))
print('Exact contact pair: X=', X, 'Y=',Y)
print('Jacobian determinant:',jac)

# Local first-variation for general vertically deformed triple strands.
v0,v1,v2=map(sp.Function,('v0','v1','v2'))
# The linearized defect at the third-corner contact (derived by IFT)
K_general=v1(x+h)+v1(x-h)-v0(x)-v2(x)
K_transverse=2*v1(x)-v0(x)-v2(x)
K_longitudinal=v1(x+h)+v1(x-h)-2*v1(x)
assert sp.simplify(K_general-K_transverse-K_longitudinal)==0
print('First-variation general defect:', K_general)
print('Transverse imbalance:',K_transverse)
print('Longitudinal symmetric difference:',K_longitudinal)

# Exact affine-gap model y0=0,y1=h+e*x,y2=2h+2e*x, with a at x=0
U=h*(1-eps)/(1+eps**2); gap=h+eps*U
third=sp.factor(U-(h+eps*(-gap)))
last=sp.factor((U+gap) - 2*(h+eps*(U-gap)))
assert third==0
assert sp.simplify(last-2*h*eps**2/(1+eps**2))==0
print('Affine gap exact defect:',last, '= O(eps^2), no linear term')

# Determine the boundary winding via an independent sampled target polygon.
def wind_for(Kfunc, xa, xb, h0=1.0, e0=0.1, n=2500):
    lo=h0/2.; hi=1.5*h0
    parts=[(np.linspace(xa,xb,n),np.full(n,lo)),
           (np.full(n,xb),np.linspace(lo,hi,n)),
           (np.linspace(xb,xa,n),np.full(n,hi)),
           (np.full(n,xa),np.linspace(hi,lo,n))]
    gx=[];gy=[]
    for xx,uu in parts:
        Xv=uu-h0
        Yv=Xv+e0*Kfunc(xx+uu-h0)
        gx.extend(Xv);gy.extend(Yv)
    z=np.asarray(gx)+1j*np.asarray(gy)
    # winding by signed angle increments
    ratios=np.roll(z,-1)/z
    total=float(np.angle(ratios).sum()/(2*math.pi))
    return round(total),total,float(np.min(np.abs(z)))

cases=[('periodic_sine',lambda x:np.sin(x), math.pi/2,5*math.pi/2, 0),
       ('monotone',lambda x:x, -1.0,1.0,-1),
       ('two_crossings',lambda x:x*x-0.25,-1.0,1.0,0),
       ('reverse_monotone',lambda x:-x,-1.0,1.0,1)]
rows=[]
for name,kfun,xa,xb,expected in cases:
    ka=float(kfun(np.array([xa]))[0]);kb=float(kfun(np.array([xb]))[0]); e0=.1
    exact=int((np.sign(e0*ka)-np.sign(e0*kb))/2)
    winding,approx,clear=wind_for(kfun,xa,xb)
    assert exact == expected == winding,(name,exact,winding)
    rows.append({'case':name,'left_x':xa,'right_x':xb,'K_left':ka,'K_right':kb,
                 'degree_from_endpoints':exact,'winding_numerical':winding,
                 'winding_unrounded':approx,'sample_min_abs_map':clear})
    print(name,'endpoint degree:',exact,'sampled boundary winding:',winding,
          'sample clearance:',round(clear,7))
with open(OUT/'square_peg_round390_393_degree_checks.csv','w',newline='') as file:
    w=csv.DictWriter(file, fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
print('All symbolic identities and independent sampled boundary winding checks passed.')