# Direction sweeps at every small spacing can miss the center

December 28, 2026. Paper counterexample to an inference about the selected families in [the direction sweep](../../SquarePeg/DefectSweep.lean). The curve constructed here contains a square.

## Claim and quantifiers

Use strict parameter order $a<b<d<c<a+1$ on a period-one Jordan curve. Write $A,B,D,C$ for the corresponding vertices, and put
$$
 \beta=(b-a)+(c-d),\qquad U=D-A,\quad V=C-B,\quad
 w=C-A,\quad F=B+C-A-D .
$$
The midpoint distance is $|F|/2$. There is **one** Jordan curve such that for every $\eta>0$ and every sufficiently small $\beta>0$, there is a compact connected family of tuples with this spacing, $c-a\le\eta$, and
$$
 U=iV,\qquad w>0\text{ real},\qquad |F|/|U|>0.00041.
$$
For any $k<1$ one can restrict to a compact connected subfamily on which the direction of $F/w$ runs through the entire arc
$$
 E_k=\{v:|v|=1,\ \Re v\le k|\Im v|\}.
$$
Every continuous request from that subfamily into $E_k$ agrees somewhere with the actual direction. The construction even gives continuous choices for prescribed spacing and direction within each of a sequence of overlapping spacing intervals. As $\beta$ tends to zero the diameters of these configurations tend uniformly to zero.

## One block

Use local time from $-2$ to $40$. Put $e=10^{-3}$ and $Z(t)=e\exp(it)$. Four arcs, each with argument in $[-1,8]$, occur in the following order, with the indicated local times:
$$
\begin{array}{c|l}
 r & A_0(r)=2er\\
 10+t & B(t)=2et+i+(1-i)Z(t)/2\\
 20+s & D(s)=1+2es+i-(1+i)Z(s)/2\\
 30+u & C_0(u)=1+2eu .
\end{array}
$$
Here are explicit polygonal connectors, traversed at constant speed in each time gap.

* Start at $(-0.02,0)$ and go straight to $A_0(-1)$.
* From $A_0(8)$ go via $(0.016,0.8)$, $(-0.01,0.8)$ and $(-0.01,\Im B(-1))$ to $B(-1)$.
* Join $B(8)$ directly to $D(-1)$.
* From $D(8)$ go via $(1.02,\Im D(8))$, $(1.02,0.8)$ and $(0.998,0.8)$ to $C_0(-1)$.
* Finish with a straight segment from $C_0(8)$ to $(1.03,0)$.

Both upper arcs have strictly increasing real coordinate since their perturbations have derivative of magnitude $e/\sqrt 2$. Their heights lie between $0.999$ and $1.001$, and their horizontal projections lie respectively in $(-0.003,0.017)$ and $(0.997,1.017)$. Thus the upper connecting segments meet these graphs only at their prescribed ends, and the lower links are disjoint except at successive endpoints. The block is simple, lies in the closed upper half-plane and meets the vertical boundary of its strip only at the initial and final points.

## Solving the diagonal and spacing equations

Take $B=B(t)$ and $D=D(s)$. For real $A,C$ the unique solution of $U=iV$ is
$$
 A=\Re D(s)-\Im B(t),\qquad C=\Im D(s)+\Re B(t).
$$
At $s=t$ these are $2et$ and $1+2et$, and $F=Z(t)$. For $0\le t\le2\pi$ and $|s-t|\le0.02$, the bound $|D'|<3e$ shows that the arc arguments $r=A/(2e)$ and $u=(C-1)/(2e)$ differ from $t$ by at most $0.03$. Thus both points lie on the designated arcs.

The local spacing is
$$
 H(t,s)=20+t-s+\frac{C-1-A}{2e}
       =20+2(t-s)+\frac{\sin t-\sin s}{2}.
$$
Indeed $D'(s)=2e+(1-i)Z(s)/2$, so $\Re D'-\Im D'=2e+e\cos s$ and
$$
 \partial_s H=-2-\tfrac12\cos s\ \in[-2.5,-1.5].
$$
As $H(t,t)=20$, every $h\in[19.97,20.03]$ determines a unique $s=s(t,h)$ with $|s-t|\le0.02$ and $H(t,s)=h$. This choice is jointly continuous, for example by inverting $x\mapsto 2x+\sin(x)/2$.

Varying $s$ from $t$ changes each of $A,C,D$ by at most $3e|s-t|$. Hence
$$
 |F-Z(t)|\le9e|s-t|\le0.18e,\qquad
 |F|\ge0.82e,\qquad |U|<2,\qquad w>0 .
$$
The last two inequalities follow directly from the coordinate bounds on the four arcs. In fact the same estimates hold for **every** equal perpendicular configuration on these four designated arcs, one vertex on each in the indicated order, with local spacing in this interval. The signs of the imaginary parts of $U$ and the real part of $V$ force $U=iV$ over $U=-iV$. The formula for $H$ then applies on the entire arc domains and its derivative bound forces $|s-t|\le0.02$.

## Continuous requests

For each $h$, the lifted angle
$$
 \phi(t,h)=t+\arg(F/Z(t)),\qquad 0\le t\le2\pi
$$
uses the principal argument in the open right half-plane. It differs from $t$ by less than $\pi/4$. In fact it is strictly increasing. At fixed $h$,
$$
 s_t=\frac{2+\cos(t)/2}{2+\cos(s)/2},\qquad
 |s_t-1|\le |s-t|/3 .
$$
Since $|D''|<e$, the derivative of $D(s(t,h))-D(t)$ has magnitude at most $3e|s_t-1|+e|s-t|\le0.04e$. The difference $F-Z(t)$ is a sum of three terms formed from this difference of $D$ values, two being real or imaginary projections. Consequently $|\partial_t F-iZ(t)|\le0.12e$ and
$$
 |\partial_t\phi-1|
 \le\frac{|\partial_t F-iF|}{|F|}
 \le\frac{0.12+0.18}{0.82}<1 .
$$
Put $\alpha=\arg(k+i)\in(\pi/4,\pi)$. The angles of $E_k$ are exactly $[\alpha,2\pi-\alpha]$. Each such angle is attained at a unique $t$ in the displayed domain, continuously in angle and $h$ by compactness and uniqueness. The corresponding tuples form a compact connected family at each spacing. For a continuous request on the family, subtract the requested angle in this interval from the actual angle. The difference is nonpositive at the left endpoint and nonnegative at the right endpoint. A zero gives the requested direction.

## One curve for all small spacings

Set $\lambda=0.998$ and $x_n=1-\lambda^n$ for integers $n\ge0$. Apply an orientation-preserving translation and positive dilation to put block $n$ between $x_n$ and $x_{n+1}$ on the real axis, with these endpoints. Multiply local time differences by
$$
 \tau_n=(1-\lambda)\lambda^n/84 .
$$
Concatenate the blocks starting at time zero. Their total duration is $42\sum_n\tau_n=1/2$. Distinct blocks have disjoint strip interiors and adjacent blocks share exactly their common endpoint. Their diameters tend to zero, so the path extends continuously and injectively to the point $1$ at time $1/2$. On the remaining half-period close it by three straight segments $1\to 1-i\to-i\to0$. The closing arc meets the first half only at $0,1$. This gives a period-one Jordan curve and exhibits an inscribed unit square.

Block $n$ supplies spacings in $[19.97\tau_n,20.03\tau_n]$. Consecutive intervals overlap since $20.03\lambda>19.97$. Any tail covers all sufficiently small positive spacings. On a sufficiently late tail $c-a\le42\tau_n\le\eta$. The similarities preserve all the direction and relative error bounds, while forcing the absolute diameters to zero.

## Limitations

This disproves an inference from the existence of such direction sweeps at every small spacing to centering or a uniform positive size bound **within the selected sweeps**. The construction does not provide a continuous choice across blocks or establish whether the sweeps admit a common centered anchor with crossings through all intermediate levels. It does not control tuples involving connectors, different blocks or the closing arc. A proof using all configurations of the same curve, or a stronger relationship between the sweeps and centered rectangles, remains possible. The example does not address square exclusion on the full curve.
