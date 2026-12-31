"""Outward interval checks for the local I/E/R classes; not global degree transport."""
from mpmath import iv
iv.dps=40
def I(a,b=None): return iv.mpf([a,b]) if b is not None else iv.mpf(a)
def arg(z): return iv.atan2(z.imag,z.real)
phi=I('1.8045'); k=-30
C=iv.mpc(1,0)
def A(t): return iv.exp(iv.mpc(1,k)*t+iv.mpc(0,phi))
def B(t): return iv.mpc(1,1)*A(t)-iv.mpc(0,1)
def F(t,j,m):
 b=B(t)
 return arg(b)-k*iv.ln(abs(b))-j*phi-m*2*iv.pi
def outlift(P,U,j):
 if j!=2:
  return k*iv.ln(abs(U))+j*phi+arg(1-P/U)+(1-j)*2*iv.pi
 zphase=arg(U)-k*iv.ln(abs(U))
 while zphase.b<0:zphase+=2*iv.pi
 while zphase.a>2*iv.pi:zphase-=2*iv.pi
 return k*iv.ln(abs(U))+zphase+arg(1-P/U)
def trans(P,U,jp,j):
 if abs(U)<abs(P):
  return k*iv.ln(abs(P))+jp*phi+iv.pi+arg(1-U/P)
 assert abs(P)<abs(U),(P,U)
 return outlift(P,U,j)
def show(name,val):
 d=val*180/iv.pi
 expected={
    'I':{'N_A':-90,'N_B':-45,'N_C':-45,'H_A':315,'H_B':90,'H_C':270},
    'E':{'N_A':270,'N_B':-405,'N_C':-45,'N_Y':180,'N_W':360},
    'R':{'N_A':270,'N_B':-45,'N_C':-45,'H_A':-45,'H_B':-270,'H_C':-90},
 }[label][name]
 assert abs(d-expected).b<I('.05')
 print(name,d)
for label,l,u,j,m in [('I','-.1447537','-.1447535',0,0),('E','-.4118346','-.4118344',1,-2),('R','-.1593652','-.1593650',1,-3)]:
 # m adjusted from numerical phase output if needed
 fl,fu=F(I(l),j,m),F(I(u),j,m)
 assert (fl<0<fu) or (fu<0<fl)
 print(label,'F',fl,fu)
 t=I(l,u);a=A(t);b=B(t);q=b+1-a
 assert b.imag.a>0 or b.imag.b<0
 ph=arg(q)-k*iv.ln(abs(q))
 while ph.b<0:ph+=2*iv.pi
 while ph.a>2*iv.pi:ph-=2*iv.pi
 assert abs(a).b<1
 if label=='I':assert abs(b).a>1 and ph.a>phi.b
 elif label=='R':assert abs(b).b<abs(a).a and ph.a>phi.b
 else:assert abs(a).b<abs(b).a and abs(b).b<1 and ph.a>0 and ph.b<phi.a
 assert ph.b<2*iv.pi
 print('radii A/B/Q:',abs(a),abs(b),abs(q),'Q phase',ph)
 show("N_A",trans(a,b,1,j)-trans(a,C,1,0))
 show("N_B",trans(b,C,j,0)-trans(b,a,j,1))
 show("N_C",trans(C,a,0,1)-trans(C,b,0,j))
 if label!='E':
  show("H_A",trans(a,b,1,j)-trans(a,q,1,2))
  show("H_B",trans(b,a,j,1)-trans(b,q,j,2))
  show("H_C",trans(C,a,0,1)-trans(C,q,0,2))
 else:
  def H(x):
   w=1+x*(a-1)
   return arg(w)-k*iv.ln(abs(w))-phi+2*iv.pi
  assert H(I('.14514'))>0>H(I('.14516'))
  assert H(I('1.18501'))<0<H(I('1.18504'))
  for xs in ('.14514','.14516','1.18501','1.18504'):print('H',xs,H(I(xs)))
  Y=1+I('.14514','.14516')*(a-1);W=1+I('1.18501','1.18504')*(a-1)
  assert abs(B(t)).b<abs(W).a and abs(W).b<abs(Y).a and abs(Y).b<1
  assert W.imag.a>0 or W.imag.b<0
  assert Y.imag.a>0 or Y.imag.b<0
  print('W/Y radii',abs(W),abs(Y))
  show("N_Y",trans(Y,a,1,1)-trans(Y,C,1,0))
  show("N_W",trans(W,a,1,1)-trans(W,C,1,0))
