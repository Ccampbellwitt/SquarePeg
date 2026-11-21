#!/usr/bin/env python3
"""Two-scale beta-flatness on the explicit nested double spiral.
This is a numerical diagnostic, not an interval-certified beta bound.
Points are sampled directly on both strands near each crossing of the
radial ray through A(t0); no meshing of full turns is needed.
"""
import csv, math
import numpy as np

def r(t): return 1/np.log(np.e+t)
def pitch(t): return r(t)-r(t+2*np.pi)
def q(t): return (r(t)+r(t+2*np.pi))/2

def beta_at(t0,s, nang=41, ndir=720):
    R=float(r(t0));p=float(pitch(t0));
    nturn=int(np.ceil(1.7*s/p))+4
    ang=3*s/R
    thetas=np.linspace(-ang, ang,nang)
    k=np.arange(-nturn,nturn+1)
    pars=t0+2*np.pi*k[:,None]+thetas[None,:]
    mask=pars>=0
    pars=np.where(mask,pars,0)
    A=r(pars)*np.exp(1j*pars)
    B=q(pars)*np.exp(1j*pars)
    center=R*np.exp(1j*t0)
    pts=np.concatenate([A[mask],B[mask]])
    zz=pts[np.abs(pts-center)<s*(1+1e-12)]-center
    angles=np.linspace(0,np.pi,ndir,endpoint=False)
    best=1e10;besttheta=None
    for theta in angles:
        proj=(zz*np.exp(-1j*theta)).real
        wid=(proj.max()-proj.min())/(2*s)
        if wid<best:
            best=wid;besttheta=theta
    return best,len(zz),nturn,besttheta

def main():
 rows=[]
 for t0 in [100,300,1000,3000,10000]:
     p=float(pitch(t0));R=float(r(t0));
     small=p/max(3,np.log(t0))
     large=math.sqrt(p*R**2)
     for typ,s in [('single-strand',small),('multi-strand',large)]:
         beta,nn,nturn,angle=beta_at(t0,s,nang=201)
         row=dict(t=t0,scale_type=typ,radius=R,pitch=p,s=s,s_over_pitch=s/p,s_over_radius2=s/(R*R),sampled_beta=beta,points_in_ball=nn,angle=angle,turns_each_direction=nturn)
         rows.append(row)
         print(f'{t0:6} {typ:14} s={s:.7g} s/p={s/p:8.2f} sampled_beta={beta:.6f} points={nn:5d}',flush=True)
 with open('/mnt/data/square_peg_round366_368_beta_transition.csv','w',newline='') as f:
     writer=csv.DictWriter(f,fieldnames=list(rows[0]));writer.writeheader();writer.writerows(rows)

if __name__ == '__main__':
 main()