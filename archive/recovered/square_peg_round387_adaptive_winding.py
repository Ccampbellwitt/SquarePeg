#!/usr/bin/env python3
"""Adaptive winding enclosure for capped double spiral Jordan polygons.

Mathematical certificate: each accepted parameter interval is affine in its
four chord vertices. Signed boundary distance is globally 1-Lipschitz.
A midpoint displacement bound therefore puts target interval in one of the
four open coordinate half-planes and permits straight-chord winding.

Shapely double-precision evaluations are used; positive numerical safety
margins are included. This is not a formally outward-rounded certificate.
"""
from pathlib import Path
import sys, csv
import numpy as np
import shapely
from square_peg_round386_two_ended_test import make_curve,eval_g


def f_signed(poly,ps):
 arr=np.asarray(ps)
 p=shapely.points(arr[:,0],arr[:,1]);boundary=poly.boundary
 dist=shapely.distance(boundary,p)
 inside=shapely.contains_xy(poly,arr[:,0],arr[:,1])
 return np.where(inside,-dist,dist)

def complete(param,coords,t,d,side):
 a=eval_g(t,param,coords);b=eval_g(t+d,param,coords)
 w=b-a;j=np.stack([-w[:,1],w[:,0]],axis=1)
 return a+side*j,b+side*j

def winding(poly,param,coords,delta,side=1,maxdepth=24,tol=1e-11):
 # All corners in parameter domain where c,d are affine: gamma(t),gamma(t+delta).
 shifts=np.mod(param[:-1]-delta,1)
 starts=np.unique(np.r_[param,shifts])
 if starts[0]!=0:starts=np.r_[0,starts]
 if starts[-1]!=1:starts=np.r_[starts,1]
 left=starts[:-1];right=starts[1:]
 increments=[];mincert=np.inf;boxes=0
 for depth in range(maxdepth+1):
  if len(left)==0:break
  mid=(left+right)/2
  cl,dl=complete(param,coords,left,delta,side)
  cr,dr=complete(param,coords,right,delta,side)
  cm,dm=complete(param,coords,mid,delta,side)
  Xmid=f_signed(poly,np.vstack((cm,dm)));Xm=Xmid[:len(left)];Ym=Xmid[len(left):]
  epsc=np.linalg.norm(cr-cl,axis=1)/2
  epsd=np.linalg.norm(dr-dl,axis=1)/2
  coverX=np.abs(Xm)-epsc
  coverY=np.abs(Ym)-epsd
  clearance=np.maximum(coverX,coverY)
  good=clearance>tol
  boxes+=int(np.count_nonzero(good))
  if np.any(good):
   lg=left[good];rg=right[good]
   cs0,ds0=cl[good],dl[good];cs1,ds1=cr[good],dr[good]
   f0=f_signed(poly,np.vstack((cs0,ds0)))
   f1=f_signed(poly,np.vstack((cs1,ds1)))
   z0=f0[:len(lg)]+1j*f0[len(lg):]
   z1=f1[:len(lg)]+1j*f1[len(lg):]
   increments.extend(np.angle(z1/z0).tolist())
   mincert=min(mincert,float(np.min(clearance[good])))
  if not np.any(~good):
   return {'W':int(round(sum(increments)/(2*np.pi))), 'rawW':sum(increments)/(2*np.pi),
           'segments':boxes, 'depth':depth, 'margin':mincert, 'min_unresolved':0}
  lo=left[~good];hi=right[~good]
  middle=(lo+hi)/2
  left=np.r_[lo,middle];right=np.r_[middle,hi]
  if len(left)>300000:
   return {'error':f'too many intervals depth={depth}', 'segments':boxes,'remaining':len(left),'width':float(max(right-left))}
 return {'error':'reached max depth', 'segments':boxes,'remaining':len(left),'width':float(max(right-left))}

def main():
 cap=int(sys.argv[1]) if len(sys.argv)>1 else 6
 poly,param,coords,T=make_curve(cap,step=.08)
 print('polygon',len(coords),'area',poly.area,'N',cap,flush=True)
 ds=[.02,.1,.25,.5]
 rows=[]
 for d in ds:
  for side,offset in [(1,d),(1,1-d),(-1,d)]:
   z=winding(poly,param,coords,offset,side=side)
   rows.append(dict(cap=cap,delta=offset,side=side,**z))
   print(f'delta={offset:.5f} side={side}:',z,flush=True)
   if 'error' in z:break
 file=Path('/mnt/data')/f'square_peg_round387_adaptive_N{cap}.csv'
 with file.open('w',newline='') as f:
  wr=csv.DictWriter(f,fieldnames=list(rows[0]));wr.writeheader();wr.writerows(rows)
 print('Saved',file)

if __name__=='__main__':main()