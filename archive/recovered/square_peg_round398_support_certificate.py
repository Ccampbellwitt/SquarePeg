#!/usr/bin/env python3
"""Rigorous grid/derivative certificate for the perpendicular-support screen.
Requires mpmath. All grid function values are interval enclosures, with no
sampling-to-continuum inference except the explicitly printed Lipschitz bound.
"""
import mpmath as mp
import math

iv=mp.iv
iv.dps=35
N=384
# rho=1 - cos(5t)/4 +7sin(3t)/20+sin(t)/5-3cos(4t)/20
# L(t)=rho(t)+rho(t+pi)=2-3cos(4t)/10
pi=iv.pi
angles=[2*pi*k/N for k in range(N)]
cos_angles=[iv.cos(t) for t in angles]
sin_angles=[iv.sin(t) for t in angles]
rho=[1-iv.cos(5*t)/4+iv.mpf(7)*iv.sin(3*t)/20+iv.sin(t)/5-iv.mpf(3)*iv.cos(4*t)/20 for t in angles]
L=[2-iv.mpf(3)*iv.cos(4*t)/10 for t in angles]
# For v = -J u, x.dot(v) = sin(theta - phi) * rho(phi)
# since cos(phi-theta+pi/2) = -sin(phi-theta) = sin(theta-phi)
# sin(theta-phi)=sin(theta)cos(phi)-cos(theta)sin(phi).
lo=float('inf'); hi=float('-inf'); worst=None
for i in range(N):
    for j in range(N):
        sin_diff=sin_angles[i]*cos_angles[j]-cos_angles[i]*sin_angles[j]
        v=L[i]-rho[j]*sin_diff
        v_lo=float(v.a);v_hi=float(v.b)
        if v_lo<lo:lo=v_lo;worst=(i,j)
        hi=max(hi,v_hi)
# We have |d/dtheta (L-rho sin(theta-phi))|<=1.2+1.95=3.15,
# |d/dphi|<=rho'+rho<=3.1+1.95=5.05.
# distance in EACH variable to nearest grid <= pi/N,
# so global lower bound >= grid min - 8.2*pi/N.
error=(8.2)*math.pi/N
bound=lo-error
print('N',N)
print('least strict interval-grid lower',lo)
print('worst grid i,j',worst)
print('Lipschitz extension loss',error)
print('certified global lower',bound)
assert bound>0.03
# positivity of rho: crude lower 1-(1/4+7/20+1/5+3/20)=0.05
assert 1-(1/4+7/20+1/5+3/20)>0
# min L exactly 17/10. At theta = pi/6,
# rho=61/40 +sqrt(3)/8? compute carefully 1+7/20+1/10+3/40=61/40; yes
r_test=mp.mpf(61)/40+mp.sqrt(3)/8
print('rho(pi/6)=61/40+sqrt(3)/8 =',mp.nstr(r_test,18))
print('min L = 17/10',1.7)
assert r_test>mp.mpf('1.7')
print('PASS: per-direction support screen holds uniformly, while minL<R')