# Square Peg research — Rounds 298–302: order-filtered spiral degree

## Scope and status
An explicit double-spiral Jordan curve only; no claim of a general square-peg proof. This is a computer-assisted calculation with `mpmath.iv` interval enclosures and bracketing for the monotone inverse radius function, plus an analytic classification of boundary ordering. Integers are Brouwer degrees of branch-specific zero maps; mod-2 counts equal parity of actual zeros under the usual isolated/transverse/generic conditions.

## Setup
For t >= 0, let r(t)=1/log(e+t), q(t)=[r(t)+r(t+2pi)]/2, A(t)=r(t)exp(it), B(u)=q(u)exp(iu). Curve goes inward along A, outward along B.

Write u=t+v, R=r(t), Q=q(u), a=A(t), b=B(u); complete the square via c=b+i(b-a), d=a+i(b-a). Let K=cos(v)+sin(v), with pi/2 < v < 2.05 and R>Q>0. Then

|c|^2=R^2+2Q^2-2RQ K,
|d|^2=2R^2+Q^2-2RQ K.

In particular |c|^2-Q^2=|d|^2-R^2=(R-Q)^2+2RQ(1-K)>0, and |d|>|c|. This forces the strand assignments (c,d)=(B,A) or (B,B) for type-I (order-preserving) squares; (A,A) and (A,B) are not type I. The implication uses monotonicity of both radii and the forward A / backward B parameter traversal.

For each X,Y in {A,B}, construct F_XY=(sin[(phi(c)-T_X(|c|))/2], sin[(phi(d)-T_Y(|d|))/2]), where T_A(s)=exp(1/s)-e and T_B(s)=q^{-1}(s). Continuous argument lifts phi are available on the tested rectangles as c and d stay in fixed quadrants after factoring out exp(it). These functions have zeros precisely at squares with c on X and d on Y. The type-I relative index mod 2 on a rectangle is [deg(F_BA)+deg(F_BB)] mod 2 when zero-free boundary conditions hold.

## Recomputed certified results
D_T=(27,T)x(1.65,1.95), coordinates (t,v).

| T | deg BA | deg BB | type-I index mod 2 |
|---:|---:|---:|---:|
| 29 | -1 | 0 | 1 |
| 35 | -1 | 0 | 1 |
| 42 | -2 | 0 | 0 |
| 50 | -2 | 0 | 0 |
| 60 | -3 | 0 | 1 |
| 70 | -4 | 0 | 0 |
| 80 | -4 | 0 | 0 |
| 90 | -5 | 0 | 1 |
| 100 | -6 | 0 | 0 |
| 110 | -7 | 0 | 1 |
| 120 | -8 | 0 | 0 |

The AB (not type I) degrees on T=29,35,42 are 0,1,1, respectively, so the strip 29<t<35 carries non-type-I degree without type-I parity change, while 35<t<42 carries type-I odd flux.

## Angular cutoff sensitivity audit
Independently reran the interval certificates for the 4 angular bands (1.65,1.95), (1.58,1.95), (1.65,2.05), (1.58,2.05), at T=35,42,60,80. All 16 regions agree: respective mod-2 type-I indices (1,0,1,0). In addition, for the lower boundary v=pi/2, upper 2.05, T=35,42,60,80,120 the same BA/BB degrees hold. This is finite-scale robust to the tested angular cutoffs only.

## Essential limitations
- Results do not exhaust the entire square configuration space. They quantify particular parameter strips and do not establish a cutoff-independent index at the spiral origin.
- The tracked long-turn square branch's v difference decreases toward pi/2. A fixed v lower threshold > pi/2 is not a valid asymptotic exhaustion of all relevant configurations. Numerical continuation data support but do not rigorously prove that limiting angular trend.
- Near the infinitely winding tip, additional square families and other order-parameter regions may contribute. They could change apparent parity patterns.
- Interval certification depends on the correctness of the interval implementation; it is reproducible computational evidence, not independently checked formal proof.

## Reproduction
1. `python square_peg_round298_cutoff_audit.py` generates `square_peg_round298_cutoff_audit.csv`.
2. `python square_peg_round298_typeI_degree.py` computes the three main nested regions.
3. The routines need `square_peg_round291_certified_winding.py` plus SciPy and mpmath.

## Moving angular fence experiment
Defined W_T={27<t<T, pi/2<v<pi/2+1.2/log(e+t)}. The upper boundary curves toward pi/2 as t increases, matching the observed turn-index drift. `square_peg_round301_moving_wedge.py` bounds the map on the curved boundary by interval rectangles that exclude zero. Results:

| T | deg BA | deg BB | type-I index mod 2 |
|---:|---:|---:|---:|
|35|-1|0|1|
|42|-2|0|0|
|60|-3|0|1|
|80|-4|0|0|
|120|-8|0|0|

The tests use a floating-point midpoint for winding after outward-rounded interval boxes exclude zero; rigorous formal verification would additionally require independently auditing the interval implementation and endpoint arithmetic. This is a reproducible computer-assisted result, not a machine-checked proof.

## Geometric interpretation of parameter scale
Let R=r(t), Q=q(t+v), and pi/2<v<2.05. Then K=cos(v)+sin(v)>0, so

|c|^2=R^2+2Q^2-2RQK<3R^2,
|d|^2=2R^2+Q^2-2RQK<3R^2.

Also |a|=R, |b|=Q<R, and the side length |b-a| <=R+Q<2R. Consequently

r(t) <= max_j |z_j| < sqrt(3) r(t), and s<2r(t).

Any zeros in a shell with t>T therefore represent genuine configurations whose entire four-vertex geometry lies in the disk of radius sqrt(3)r(T), providing a direct physical-scale interpretation of the measured degree flux.

## Unresolved
There is no cutoff-independent parity at the singular point yet. Tested windows are subregions of the full configuration space; degrees can gain new roots across the other boundaries. We have not proved eventual stabilization or nonstabilization of a renormalized local degree. In particular, nothing here proves or disproves the unrestricted Square Peg Conjecture.