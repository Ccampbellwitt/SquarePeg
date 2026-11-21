#!/usr/bin/env python3
"""Round 382: geometric oriented contact factors near the logarithmic double-spiral tip.

All global parameterizations are explicit and direction-correct. These are
three-point contact diagnostics and partial contributions only; NOT complete
fixed-delta winding numbers and NOT a computer-assisted proof for every t.

Requires mpmath; stdlib csv. 60 decimal digits are used.
"""
import csv
from pathlib import Path
import mpmath as mp
mp.mp.dps=65
pi=mp.pi
OUT=Path(__file__).parent

def r(t):return 1/mp.log(mp.e+t)
def q(t):return (r(t)+r(t+2*pi))/2

def raw(t,u,U,V):
    a=mp.mpc(U(t),0)
    b=V(u)*mp.exp(1j*(u-t))
    v=b-a;c=a+1j*v;d=b+1j*v
    return abs(c)-U(t+mp.arg(c)),abs(d)-V(t+mp.arg(d))

def local_data(t0,label):
    t=mp.mpf(t0)
    gap=(r(t)-r(t+2*pi))/2
    if label=='A_to_B':
        U=r;V=q;shift=mp.mpf(0)
        # alpha_A(t)=t/[3(1+t)], alpha_B(u)=1/3+1/[3(1+u)]
        alpha_start=lambda t:t/(3*(1+t))
        alpha_next=lambda u:mp.mpf(1)/3+1/(3*(1+u))
        radial_to_signed_first=+1
        radial_to_signed_fourth=-1
        dt_dalpha_sign=+1
        label_ribbon='interior'
    else:
        U=q;V=lambda u:r(u+2*pi);shift=2*pi
        # B(t) first, A(u+2pi) second after winding around S1
        alpha_start=lambda t:mp.mpf(1)/3+1/(3*(1+t))
        alpha_next=lambda u:1+ (u+2*pi)/(3*(1+u+2*pi))
        radial_to_signed_first=-1
        radial_to_signed_fourth=+1
        dt_dalpha_sign=-1
        label_ribbon='exterior'
    h=gap/U(t);eps0=(mp.mpf('0.5')-1/pi)*h*h
    eps=mp.findroot(lambda e:raw(t,t+e,U,V)[0],(eps0/2,eps0*mp.mpf('1.5')),tol=mp.mpf('1e-58'))
    u=t+eps
    Fc,Fv=raw(t,u,U,V)
    assert abs(Fc)<mp.mpf('1e-55') and Fv>0 and Fv<gap
    # Maintain one fixed global parameter separation alpha_next(u)-alpha_start(t),
    # rather than fixing the local angle difference (u-t).
    # alpha_next'(u)*u'(t)=alpha_start'(t).
    # alpha_next' <0 if AB, alpha_next' >0 if BA.
    uprime = -((1+u+shift)/(1+t))**2
    fc_t_fixed_delta=mp.diff(lambda tt: raw(tt,u+uprime*(tt-t),U,V)[0],t)
    signed_derivative_alpha_sign=int(mp.sign(fc_t_fixed_delta))*radial_to_signed_first*dt_dalpha_sign
    fourth_sign=int(mp.sign(Fv))*radial_to_signed_fourth
    contact_half=-mp.mpf('0.5')*signed_derivative_alpha_sign*fourth_sign
    delta=(alpha_next(u)-alpha_start(t)) % 1
    return {'depth_t':t0, 'ribbon':label_ribbon, 'first_second':label,
         'boundary_separation':mp.nstr(delta,17), 'angular_offset_eps':mp.nstr(eps,17),
         'fourth_radial_residual':mp.nstr(Fv,17),
         'fixed_separation_du_dt':mp.nstr(uprime,15),
         'd_radial_contact_dt_fixed_separation':mp.nstr(fc_t_fixed_delta,17),
         'signed_third_corner_crossing':signed_derivative_alpha_sign,
         'signed_fourth_corner':fourth_sign,
         'ray_half_index':mp.nstr(contact_half,4)}

def elementary_tests():
    # For (cos kt, sin kt), the exact oriented contact formula returns k.
    for k in [1,2,-1,-3]:
        total=0
        for j in range(2*abs(k)):
            t=(mp.mpf(1)/2+j)*pi/abs(k)
            xprime=-k*mp.sin(k*t)
            y=mp.sin(k*t)
            total+=-mp.sign(y)*mp.sign(xprime)/2
        assert int(total)==k,(k,total)
    print('Ray-crossing identity independently checked on degrees +1,+2,-1,-3.')
    # Exact contact-transport identity on F=(cos t, sin t - delta):
    # W=0 for delta<-1, W=+1 for -1<delta<1, W=0 for delta>1.
    for delta,expected in [(-1.5,0),(-.5,1),(0,1),(.5,1),(1.5,0)]:
        contacts=[mp.pi/2,3*mp.pi/2]
        val=-sum(mp.sign(mp.sin(t)-delta)*mp.sign(-mp.sin(t)) for t in contacts)/2
        assert int(val)==expected,(delta,val)
    # As delta crosses +1, contact at t=pi/2 has x_t=-1, dy/delta=-1:
    # delta W = -sign(x_t)*sign(dY/delta)=-1.
    assert -int(mp.sign(-1))*int(mp.sign(-1))==-1
    print('Contact-transport jump checked on F=(cos t, sin t-delta).')

if __name__=='__main__':
    elementary_tests()
    rows=[]
    for depth in [30,100,300,1000,3000,10000]:
        for ribbon in ['A_to_B','B_to_A_next']:
            rows.append(local_data(depth,ribbon))
    file=OUT/'square_peg_round382_contact_orientation.csv'
    with file.open('w',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    print('depth   ribbon      delta       c-cross   fourth-side    1/2 index')
    for row in rows:
        print(f"{row['depth_t']:>5}   {row['first_second']:<12} {float(row['boundary_separation']):>10.7f}    {row['signed_third_corner_crossing']:+d}          {row['signed_fourth_corner']:+d}            {row['ray_half_index']}")
    print('Wrote',file)