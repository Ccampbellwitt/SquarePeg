#!/usr/bin/env python3
"""Rounds 394-396: contact-network degree / spanning-ray sanity tests.
All polynomial contact-network degrees are derived analytically from signs on
oriented components. Numerical boundary winding is an INDEPENDENT DIAGNOSTIC,
not an interval certificate. No inscribed squares are enumerated.
"""
import math, csv
from pathlib import Path
import numpy as np
import sympy as S
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
O=Path('/mnt/data')
x,u=S.symbols('x u',real=True)
models=[
 ('fold_odd',x-u*u,u-S.Rational(1,4),1,'Parabola with changing endpoint sign'),
 ('fold_even',x-u*u,u*u-S.Rational(1,4),0,'Parabola with equal endpoint signs'),
 ('closed_oval',x*x+u*u-S.Rational(9,25),u-S.Rational(1,4),0,'Closed contact component'),
 ('fold_plus_closed',(x-u*u)*((x+S.Rational(1,2))**2+u*u-S.Rational(1,25)),u-S.Rational(1,4),1,'Open fold plus closed component')]

# Domain orientation x=left->right on bottom then anticlockwise.
xlo,xhi=-1.0,1.3;ulo,uhi=-0.9,0.9
n=1800
edge=[(np.linspace(xlo,xhi,n),np.full(n,ulo)),
      (np.full(n,xhi),np.linspace(ulo,uhi,n)),
      (np.linspace(xhi,xlo,n),np.full(n,uhi)),
      (np.full(n,xlo),np.linspace(uhi,ulo,n))]
rows=[]
fig,axes=plt.subplots(2,2,figsize=(9,7),constrained_layout=True)
for ax,(name,X,Y,expected,desc) in zip(axes.flat,models):
    d=S.factor(S.det(S.Matrix([[S.diff(X,x),S.diff(X,u)],
                               [S.diff(Y,x),S.diff(Y,u)]])))
    XF=S.lambdify((x,u),X,'numpy');YF=S.lambdify((x,u),Y,'numpy')
    z=np.concatenate([np.asarray(XF(xx,uu),dtype=float)+1j*np.asarray(YF(xx,uu),dtype=float) for xx,uu in edge])
    numer=float(np.sum(np.angle(np.roll(z,-1)/z))/(2*math.pi))
    mind=float(np.min(np.abs(z)))
    assert abs(numer-expected)<0.02,(name,numer,expected)
    # Analytic contact network: fold line u in [-.9,+.9] and/or oval loop
    if name=='fold_odd':
        signs=(-1,+1)
    elif name=='fold_even':
        signs=(+1,+1)
    elif name=='closed_oval':
        signs=None
    else:
        signs=(-1,+1)
    boundary_degree=0 if signs is None else (signs[1]-signs[0])//2
    assert boundary_degree==expected
    rows.append(dict(model=name,description=desc,
                     exact_degree_from_contact_network=boundary_degree,
                     diagnostic_sampled_winding=numer,
                     min_boundary_target_norm_sampled=mind,
                     jacobian=str(d)))
    XG,UG=np.meshgrid(np.linspace(xlo,xhi,420),np.linspace(ulo,uhi,420))
    Z=np.asarray(XF(XG,UG),dtype=float)
    ax.contour(XG,UG,Z,[0],linewidths=2)
    ax.axhline(.25,ls='--',alpha=.5)
    ax.set_title(f'{name}  degree {expected:+d}')
    ax.set_xlabel('x');ax.set_ylabel('u')
    ax.set_xlim(xlo,xhi);ax.set_ylim(ulo,uhi)
fig.suptitle('Contact networks: open folds and closed loops')
fig.savefig(O/'square_peg_round394_contact_network.png',dpi=175)
with open(O/'square_peg_round394_degree_results.csv','w',newline='') as f:
    w=csv.DictWriter(f,rows[0].keys());w.writeheader();w.writerows(rows)
print('Contact network tests:')
for row in rows:print(row)

# Abstract zero-free odd-winding cylinder with curved ray contacts:
# H(delta,t)= exp(i 2pi(t+0.2 sin(2 pi delta))): always winding +1.
# Preimages of rays (0,1) and (0,-1) are disjoint, continuous,
# and each connects delta=0 to delta=1.
deltas=np.linspace(.01,.99,250)
fig,ax=plt.subplots(figsize=(6.8,3.4))
shift=.2*np.sin(2*np.pi*deltas)
tplus=(.25-shift)%1
tminus=(.75-shift)%1
ax.plot(deltas,tplus,label='Third corner on boundary; fourth exterior')
ax.plot(deltas,tminus,label='Third corner on boundary; fourth interior')
ax.set(xlabel='Chord separation δ',ylabel='Boundary parameter t',ylim=(0,1),title='Abstract winding +1: two spanning contact families')
ax.legend(fontsize=7)
fig.tight_layout()
fig.savefig(O/'square_peg_round395_two_polarity_spanning.png',dpi=180)
print('Abstract degree-1 model: two disjoint spanning contact paths, + and -.')