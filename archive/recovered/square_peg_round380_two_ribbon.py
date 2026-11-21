#!/usr/bin/env python3
"""Pitch-gradient unfolding on BOTH adjacent radial ribbons.
These are three-point contacts; no square enumeration.
Output numerically high precision, not interval certificates.
"""
import csv
from pathlib import Path
import mpmath as mp
mp.mp.dps=85
PI=mp.pi
out=Path('/mnt/data')

def r(t):return 1/mp.log(mp.e+t)
def rp(t):return -1/((mp.e+t)*mp.log(mp.e+t)**2)
def q(t):return (r(t)+r(t+2*PI))/2
def qp(t):return (rp(t)+rp(t+2*PI))/2
def A_next(t):return r(t+2*PI)
def half_gap(t):return (r(t)-r(t+2*PI))/2
def half_gap_prime(t):return (rp(t)-rp(t+2*PI))/2

def eval_contact(t,eps,U,V):
    a=mp.mpc(U(t),0); b=V(t+eps)*mp.exp(1j*eps)
    w=b-a; c=a+1j*w;v=b+1j*w
    pc=mp.arg(c);pv=mp.arg(v)
    Fc=abs(c)-U(t+pc)
    Fv=abs(v)-V(t+pv)
    IA=U(t+pc)**2-U(t)**2
    IB=V(t+pv)**2-V(t+eps)**2
    balance=(abs(v)**2-V(t+pv)**2)
    return Fc,Fv, IA-IB,balance

rows=[]
for t0 in [30,100,300,1000,3000,10000,100000,1000000]:
    t=mp.mpf(t0); d=half_gap(t);dp=half_gap_prime(t)
    rec={'t':t0}
    for name,U,V,interpret in [
        ('AB_interior',r,q,'inside the A-to-B ribbon'),
        ('BA_exterior',q,A_next,'outside in the B-to-next-A ribbon'),
    ]:
        R=U(t);h=d/R
        guess=(mp.mpf('.5')-1/PI)*h*h
        root=mp.findroot(lambda e:eval_contact(t,e,U,V)[0],(guess/2,guess*mp.mpf('1.5')),tol=mp.mpf('1e-72'))
        Fc,Fv,D,balance=eval_contact(t,root,U,V)
        assert abs(Fc)<mp.mpf('1e-70') and abs(D-balance)<mp.mpf('1e-63')
        assert 0<Fv<d
        rec[name+'_eps_over_h2']=float(root/h**2)
        rec[name+'_residual']=mp.nstr(Fv,19)
        rec[name+'_normalized_pitch_gradient']=float(Fv/(-dp*d/R))
        rec[name+'_polarity']=interpret
    rec['outer_inner_residual_ratio']=float(mp.mpf(rec['BA_exterior_residual'])/mp.mpf(rec['AB_interior_residual']))
    rows.append(rec)
with (out/'square_peg_round380_two_ribbon.csv').open('w',newline='') as f:
    w=csv.DictWriter(f,fieldnames=rows[0].keys());w.writeheader();w.writerows(rows)
print('t, AB inside residual, BA outside residual, BA/AB, normalized pitch ratios')
for z in rows:
    print(z['t'],z['AB_interior_residual'],z['BA_exterior_residual'],f"{z['outer_inner_residual_ratio']:.9f}",
    f"{z['AB_interior_normalized_pitch_gradient']:.9f}",f"{z['BA_exterior_normalized_pitch_gradient']:.9f}")
print('NOTE: opposite corner polarity does NOT imply opposite winding degree.')