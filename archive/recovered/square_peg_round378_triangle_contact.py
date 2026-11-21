"""High precision *three-point* contact of a square completion across adjacent spiral strands.
Solve c on outer strand A with a on A and b on B; classify fourth corner d
without seeking four-point squares. Useful for measuring next-order unfolding.
"""
import mpmath as mp, csv
from pathlib import Path
mp.mp.dps=78
PI=mp.pi

def r(t):return 1/mp.log(mp.e+t)
def q(t):return (r(t)+r(t+2*PI))/2

def point(t,eps):
    ra=r(t);rb=q(t+eps)
    br=rb*mp.cos(eps); bi=rb*mp.sin(eps)
    wr=br-ra; wi=bi
    cr=ra-wi;ci=wr
    dr=br-wi; di=bi+wr
    # complex rotations removed; angles referenced to t
    ac=mp.atan2(ci,cr);ad=mp.atan2(di,dr)
    fc=mp.sqrt(cr*cr+ci*ci)-r(t+ac)
    fd=mp.sqrt(dr*dr+di*di)-q(t+ad)
    return fc,fd,ac,ad

rows=[]
for t0 in [30,100,300,1000,3000,10000,100000]:
    t=mp.mpf(t0);d=(r(t)-r(t+2*PI))/2
    delta=d/r(t)
    k=mp.mpf('0.5')-1/PI
    guess=k*delta**2
    try:
        eps=mp.findroot(lambda e:point(t,e)[0],(guess*mp.mpf('0.5'),guess*mp.mpf('1.5')),tol=mp.mpf('1e-65'))
    except ValueError:
        eps=mp.findroot(lambda e:point(t,e)[0],guess,solver='newton',tol=mp.mpf('1e-60'))
    fc,fd,ac,ad=point(t,eps)
    rows.append({'t':t0,'epsilon':mp.nstr(eps,22),'epsilon_over_(d_over_r)^2':float(eps/delta**2),
                 'fourth_corner_radius_residual':mp.nstr(fd,20), 'fourth_corner_residual_over_d3_r2':float(fd/(d**3/r(t)**2)),
                 'residual_sign': 'outside B; inside A-B band' if fd>0 else 'inside B; outside A-B band'})
with (Path('/mnt/data')/'square_peg_round378_triangle_contacts.csv').open('w',newline='') as fp:
    wr=csv.DictWriter(fp,fieldnames=list(rows[0]));wr.writeheader();wr.writerows(rows)
for z in rows:
    print(z['t'],z['epsilon_over_(d_over_r)^2'],z['fourth_corner_residual_over_d3_r2'],z['residual_sign'])