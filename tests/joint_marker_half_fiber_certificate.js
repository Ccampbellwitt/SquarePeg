// Exact interval certificate for the joint marker half-fiber counterexample.
// Standalone ES2020 or later; no dependencies. Geometry constants are exact
// binary64 numbers represented by the literals, except sqrt(1/2) and pi enclosed.

const buf=new ArrayBuffer(8), fv=new Float64Array(buf), bv=new BigUint64Array(buf);
function up(x){if(!Number.isFinite(x))return x;if(x===0)return Number.MIN_VALUE;fv[0]=x;bv[0]+=x>0?1n:-1n;return fv[0]}
function dn(x){return -up(-x)}
const I=(a,b=a)=>[a,b], plus=(a,b)=>[dn(a[0]+b[0]),up(a[1]+b[1])],neg=a=>[-a[1],-a[0]],minus=(a,b)=>plus(a,neg(b));
function mul(a,b){let t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return[dn(Math.min(...t)),up(Math.max(...t))]}
function div(a,b){if(b[0]<=0&&b[1]>=0)return[-Infinity,Infinity];return mul(a,[dn(1/b[1]),up(1/b[0])])}
function sq(a){return a[0]<=0&&a[1]>=0?[0,up(Math.max(a[0]*a[0],a[1]*a[1]))]:[dn(Math.min(a[0]*a[0],a[1]*a[1])),up(Math.max(a[0]*a[0],a[1]*a[1]))]}
function sqrtI(a){let lo=Math.sqrt(Math.max(a[0],0)),hi=Math.sqrt(Math.max(a[1],0));while(lo>0&&up(lo*lo)>a[0])lo=dn(lo);while(dn(hi*hi)<a[1])hi=up(hi);return[lo,hi]}
function hull(a,b){return[Math.min(a[0],b[0]),Math.max(a[1],b[1])]}
function clip(a,b){return[Math.max(a[0],b[0]),Math.min(a[1],b[1])]}
const PI=I(3.141592653589793,3.1415926535897936), one=I(1),zero=I(0);
function trigPoint(x,cos){let y=I(x),x2=sq(y),term=cos?one:y,s=term;for(let k=1;k<=40;k++){let d=cos?(2*k-1)*(2*k):(2*k)*(2*k+1);term=div(neg(mul(term,x2)),I(d));s=plus(s,term)} // For |x|<=7, omitted tail < 1e-40
return plus(s,I(-1e-40,1e-40))}
function trigI(a,cos){if(a[1]-a[0]>2||!Number.isFinite(a[0]+a[1]))return I(-1,1);let m=(a[0]+a[1])/2,rad=up(Math.max(m-a[0],a[1]-m));if(Math.abs(m)>7)return I(-1,1);let r=plus(trigPoint(m,cos),I(-rad,rad));return clip(r,I(-1,1))}
const D=(v,d=zero)=>({v,d}), dc=x=>D(typeof x==="number"?I(x):x), add=(a,b)=>D(plus(a.v,b.v),plus(a.d,b.d)),sub=(a,b)=>D(minus(a.v,b.v),minus(a.d,b.d)),dmul=(a,b)=>D(mul(a.v,b.v),plus(mul(a.d,b.v),mul(a.v,b.d))),scale=(a,c)=>D(mul(a.v,c),mul(a.d,c)),dd=(a,c)=>D(div(a.v,c),div(a.d,c));
function dtrig(a,cos){let v=trigI(a.v,cos),s=trigI(a.v,!cos);return D(v,mul(cos?neg(s):s,a.d))}
function dhull(a,b){return D(hull(a.v,b.v),hull(a.d,b.d))}
const q=I(.7071067811865475,.7071067811865476);
const E={A:{c:zero,s:one,cx:I(0),cy:I(.5),s1:I(.62),s2:I(.35)},B:{c:one,s:zero,cx:I(.5),cy:I(0),s1:I(.62),s2:I(.35)},C:{c:q,s:neg(q),cx:I(.5),cy:I(.5),s1:I(.8),s2:I(.35)}};
// decimal constants interpreted as exact binary doubles; all inside strict support margins.
// ro exact binary double 1.3.
const ro=I(1.3), den=minus(ro,one),w=["B","C","A"];
function twist(p,key){let {c,s,cx,cy,s1,s2}=E[key],x=sub(p[0],dc(cx)),y=sub(p[1],dc(cy));let u=dd(add(scale(x,c),scale(y,s)),s1),v=dd(sub(scale(y,c),scale(x,s)),s2);let r2=plus(sq(u.v),sq(v.v)),r=sqrtI(r2);
if(r[1]<=1||r[0]>=ro[1])return p;
let rr=clip(r,[1,ro[1]]),dr=div(plus(mul(u.v,u.d),mul(v.v,v.d)),rr);
let angle=D(div(mul(mul(I(2),PI),minus(ro,rr)),den),div(neg(mul(mul(I(2),PI),dr)),den));
let cw=dtrig(angle,true),sw=dtrig(angle,false),U=scale(sub(dmul(cw,u),dmul(sw,v)),s1),W=scale(add(dmul(sw,u),dmul(cw,v)),s2);
let out=[add(dc(cx),sub(scale(U,c),scale(W,s))),add(dc(cy),add(scale(U,s),scale(W,c)))];
if(r[0]<1||r[1]>ro[1])return[dhull(out[0],p[0]),dhull(out[1],p[1])];return out;
}
const V={Y:[0,0],X:[0,1],Z:[1,0],P:[.7,1]};
function evalArc(a,b,l,r){let T=D(I(l,r),one),p=V[a],z=V[b];let out=p.map((v,j)=>add(dc(v),scale(T,minus(I(z[j]),I(v)))));for(let k of w)out=twist(out,k);return {x:out[0],y:out[1],f:sub(out[1],out[0])}}
function sign(a){return a[0]>0?1:a[1]<0?-1:0}
function isolate(a,b){let roots=[],todo=[[0,1]],count=0,unres=[];while(todo.length){let [l,r]=todo.pop();count++;let A=evalArc(a,b,l,r);if(sign(A.f.v))continue;if(A.x.v[1]<0)continue;let ds=sign(A.f.d);if(ds){let B=evalArc(a,b,l,l),C=evalArc(a,b,r,r),ls=sign(B.f.v),rs=sign(C.f.v);if((l===0&&a==="Y"&&rs)||(r===1&&b==="Y"&&ls))continue;if(ls&&rs){if(ls===rs)continue;if(A.x.v[0]>0&&r-l<1e-11){roots.push({a,b,l,r,sg:ds,x:A.x.v});continue}}}if(r-l<1e-15||count>3000000){unres.push({l,r,x:A.x.v,f:A.f.v,d:A.f.d});if(unres.length>20)break;continue;}let m=(l+r)/2;todo.push([m,r],[l,m])}return{a,b,count,roots,unres}}

function assert(x,msg){if(!x)throw Error(msg)}
// Exact integer bound for omitted Taylor terms at |x|<=7.
let fact=1n;for(let j=1n;j<=82n;j++)fact*=j;
assert(7n**82n*10n**40n<fact,"Taylor remainder bound");
const cert=[["X","Y"],["Y","Z"],["Z","P"],["P","X"]].map(([a,b])=>isolate(a,b));
assert(cert.every(R=>R.unres.length===0),"unresolved parameter intervals");
const [Aleg,Bleg,Cleg,Dleg]=cert.map(R=>R.roots);
assert(Aleg.length===15&&Bleg.length===5&&Cleg.length===14&&Dleg.length===5,"root counts");
let sheet=-1, rp=null, masses=[{},{}], rows=[];
for(let [j,path] of [Cleg,Dleg].entries()){
 for(let R of path){
  let rr=R.sg>0?sheet+1:sheet;sheet+=R.sg;
  const count=L=>{let n=0;for(let T of L){assert(T.x[0]>R.x[1]||T.x[1]<R.x[0],"radial intervals overlap");if(T.x[0]>R.x[1])n+=T.sg}return n};
  let al=count(Aleg),be=count(Bleg),k=al+","+be;
  if(rr===-1)masses[j][k]=(masses[j][k]||0)+R.sg;
  rows.push({j,l:R.l,r:R.r,x:R.x,sg:R.sg,rr,al,be});
 }
 if(j===0)rp=sheet;
}
assert(rp===-1&&sheet===0,"lift at P/X");
assert(masses.every(M=>Object.values(M).reduce((a,b)=>a+b,0)===0),"complete r half masses");
assert(masses[0]["0,0"]===-1&&(masses[1]["0,0"]||0)===0,"exact split half masses");
const result={counts:cert.map(R=>({a:R.a,b:R.b,intervals:R.count,hits:R.roots.length})),masses,rows,allRayIntervals:cert.map(R=>R.roots)};
console.log(JSON.stringify(result,null,2));
