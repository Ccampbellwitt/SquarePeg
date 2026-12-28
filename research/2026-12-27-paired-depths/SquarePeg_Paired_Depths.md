# Inscribed squares and the cumulative variation of two arms

27 December 2026 · Follow-up to SquarePeg_All_Shifts.md

**Status.** A paper proof of a sufficient criterion, with a Lean verification of the analytic implications. The topological argument is on paper. The unrestricted Square Peg Conjecture and C4 remain open. The previous note is included in the accompanying archive and is cited as AS below.

## 1. The conclusion

Let $\Gamma$ be a Jordan curve with bounded complementary domain $\Omega$. Assume there is an interior point $O$ and a finite collection of distinct rays from $O$ with successive angular gaps at most $\pi$. Each ray meets $\Gamma$ at exactly one point $E$, and the perpendicular line through $E$ supports $\Gamma$. Two antipodal rays suffice, for example along a diameter whose open segment is interior.

Measure depth from $E$ toward $O$ and height perpendicular to the axis. At a **candidate** the two short punctured arms are on opposite sides of the axis and their unsigned heights lie strictly between zero and depth. Assume that at each candidate the two arms are graphs of continuous unsigned heights $f,g$ over depth on some $[0,L]$. Thus $f(0)=g(0)=0$ and $0<f(y),g(y)<y$ for $0<y\le L$.

For a function $f$ on $[0,S]$ put
$$
  V_f^\pm(S)=\sup_{\mathcal P}\sum_{i=1}^n
               \max\{0,\ \pm(f(y_i)-f(y_{i-1}))\},
$$
where $\mathcal P$ ranges over partitions $0=y_0<\dots<y_n=S$. Write $N=V_f^-+V_g^-$ for the combined falls and $P=V_f^++V_g^+$ for the combined rises. Either sum may be infinite. Each sums movement as the depth increases. They measure height, not arc length.

**Theorem.** If $\Gamma$ has no square then at one fixed candidate, for every sufficiently small $S>0$,
$$
 \boxed{\quad N(S)>(\sqrt 2-1)S,\qquad
              P(S)>\frac{\sqrt 5-1}{2}S .\quad}                 \tag{1}
$$
At that same candidate, every sufficiently small cutoff has the common interval property of §2 and the record restrictions of §6. No bound on the slopes is assumed.

Thus a square is guaranteed if at every candidate at least one inequality of (1) fails along a sequence of depths tending to zero. The combined total variation must exceed $1.03224 S$ in a counterexample at this tip, since the two constants sum to approximately $1.03224755$. The exact sum works as a sufficient threshold. One can also use any of the other sufficient tests in AS or §6 independently at other candidates.

**Why compare the arms together?** The separate deficit tests in AS used a support depth chosen using the other graph. Two such choices need not coincide. We now put the farther of the two marks at a prescribed depth. Both integrals are evaluated at a single displacement. This gives an actual decrease and recovery in the sum of two heights, even if the two graphs contribute very different amounts.

## 2. The common interval

At the candidate selected under square exclusion, let $T$ be any sufficiently small positive cutoff. There are numbers $s,t,h,u$ with
$$
 \begin{gathered}
 \max(s,t)=T,\qquad 0<u\le h<\min(s,t),\qquad
 D=t-s,\quad d=|D|,\quad r=s-h,\quad x=t-h,\\
 f(s)+g(t)>h=f(r)+g(x),\\
 \int_{s-u}^s f+\int_{t-u}^t g\le\frac{u^2-D^2}{2}.              \tag{2}
 \end{gathered}
$$
In particular $d<u$ by strict positivity. The two intervals of length $u$ overlap. Their endpoints may differ by $d$. A stronger part of the conclusion is
$$
 A=f(s)-f(r)-D\ge0,\qquad B=g(t)-g(x)+D\ge0,
 \qquad D>0\Rightarrow A=0,\quad D<0\Rightarrow B=0.           \tag{3}
$$
For $D\ne0$ this gives three genuine boundary vertices. In coordinates with the arms at $-f$ and $g$, the four vertices in order are
$$
 (r,-f(r)),\ (x,g(x)),\ (t,g(x)-D),\ (s,-f(r)-D).
$$
The side vectors are $(D,h)$ and $(h,-D)$. The last two vertices have the intended boundary heights exactly when $B=0$ and $A=0$, respectively. At $D=0$ both inequalities may be strict, so the argument guarantees only two boundary vertices in that case. The strict sum $A+B>0$ is precisely why these data alone do not give a square.

Write $c=\sqrt 2-1$ and $b=(\sqrt5-1)/2$. For some common offset $0<z<u$ one has
$$
 \begin{aligned}
 [f(r)-f(s-z)]+[g(x)-g(t-z)]&>c(h+d),\\
 [f(s)-f(s-z)]+[g(t)-g(t-z)]&>c(h+d).
 \end{aligned}                                                   \tag{4}
$$
For another offset $0<w\le u$ the combined rise exceeds $b(w+d)$. All these estimates refer to the same placement. In particular the earlier depths $r,x$, the intermediate depths and the outer depths all lie in the single interval $[T-h-d,T]$. The strict inequalities are for sums. Neither arm individually has to account for a prescribed fraction.

## 3. Proof of the common cutoff

### Input from the preceding argument

Use AS §§2–4, which precede all slope and mean tests. Under square exclusion these sections force one active candidate. The global step uses the odd residual winding from [Hugelmeyer, Lemma 1](https://arxiv.org/pdf/2301.01340). The local step in AS uses the degree of two ordered lifted levels to give $k=1$ for the pair of graphs. The argument here retains those paper dependencies. It does not assume that either arm passes any of the four tests in AS.

Extend the two functions by zero at negative depths and constantly past $L$. In independent variables $t,h,D$ let $s=t-D,\ r=s-h,\ x=t-h$. Put
$$
 \mathcal U=\int_{s-h}^s f+\int_{t-h}^t g+\frac{D^2-h^2}{2},\quad
 p=f(s)+g(t)-h,\quad q=h-f(r)-g(x),\quad C=-A .
$$
Then $\nabla_{t,h,D}\mathcal U=(p+q,-q,C)$ with $p+q=A+B$. No derivatives of the graphs are needed. When $h>0$, a simultaneous zero of $p,q,C$ with genuine positive depths gives a nondegenerate square by §2.

For fixed $t=T$ the top tangential degree in AS (4), in coordinates $(h,D)$ and restricted to $p>0$, is
$$
                     \deg((q,-C),\ p>0)=k-1=0.                \tag{5}
$$
The change $x=T-h$ reverses orientation, as does replacing $C$ by $-C$. This degree includes the full compact set of selected zeros. The old proof computes it by rotating the counting direction on a rectangle with an extra strip of degree one. Enlarging its $D$ interval below does not affect it since $C$ is nonzero on the added part.

### A smooth approximation of the maximum

Choose $0<\epsilon<T$ and set
$$
 \eta(D)=\frac{\sqrt{D^2+\epsilon^2}-D-\epsilon}{2},\quad
 t=y-\beta\eta(D),\quad s=t-D,\quad
 \alpha=-\beta\eta'(D),\qquad 0\le\beta\le1 .
$$
Thus $0\le\alpha\le1$, with $\eta(0)=0$ and
$\max(-D,0)-\epsilon/2\le\eta(D)\le\max(-D,0)$. For $\beta=1$, $y\le\max(s,t)\le y+\epsilon/2$. We will first transport (5) from $\beta=0$ to $\beta=1$, then let $\epsilon$ tend to zero.

Take a common modulus of continuity $\omega$ of the extended graphs, tending to zero at zero, and put $M=6T+3\omega(2T)$. Shrink $T$ so $2T+M<L$. On the box
$$
                0\le y\le T,\quad 0\le h\le2T,\quad |D|\le M
$$
write $U(y,h,D)=\mathcal U(t,h,D)$. The partial derivatives are
$$
              (p+q,\ -q,\ J),\qquad
              J=C+\alpha(p+q)=-(1-\alpha)A+\alpha B .           \tag{6}
$$
All positive arguments lie in the original chart. For $|D|\ge M/2$ we have $|J-D|\le\omega(2T)$, so $J$ has the sign of $D$ and $U\ge(D^2-h^2)/2>0$.

### Faces of the box and the degree

At $h=0$ one has $J=D$ and $U=0$ when $D=0$. At $y=0$ and $D>0$, $s\le0\le t$. Then $A=-D<0$ and $B>0$ since $g(x)<t\le D$ when $x>0$, and $g(x)=0$ otherwise. Thus $J>0$. The case $D<0$ gives $J<0$ by interchanging the arms. At $y=D=0$, $q=h$ and $U=-h^2/2$.

At $h=2T$ we always have $x<0$ since $t\le T+\epsilon/2$. If $r\le0$ then $q=h>0$. If $r>0$, then $D<0$, $t\le T$, $-D>2T-t\ge T$ and $r<-D$. Hence
$$
 J=D+(1-\alpha)(f(r)-f(s))+\alpha g(t)<0 .
$$
So whenever $J=0$ on this face the $h$ component points inward.

At a top tangential zero $q=J=0$ with $p\ge0$, (6) gives
$$
                     A=\alpha p,\qquad B=(1-\alpha)p.
$$
For $h>0$ this forces $r,x>0$. For example, $r\le0$ would imply $h=g(x)<x\le D$ and $D\le f(s)<h$ by $A\ge0$ and $s\le h$, a contradiction. The other side is symmetric. Consequently $p=0$ is impossible by square exclusion. This genuine-depth argument also rules out every interior critical point. At $h=0$ a top zero would require $D=0$, where $q=-f(T)-g(T)<0$. Thus the top zeros with $p>0$ stay compactly in the open face throughout the $\beta$ homotopy, with no crossing of $p=0$. By (5) their degree in $(h,D)$ for $(q,-J)$ is zero throughout.

### Why a shortening fails

For completeness, specialize the index argument of AS §5 to the new box at $\beta=1$. Let $K$ be all the top tangential zeros with $p>0$. Suppose $U(T,u,D)>0$ for every $(T,h,D)\in K$ and $0<u\le h$.

There is a horizontal segment at $y=T,h=\ell$ with $U>0$ for every $D$, for any sufficiently small $\ell>0$. Indeed one of $s,t$ is in $[T,T+\epsilon/2]$. The corresponding graph has a strictly positive minimum on $[T/2,3T/2]$, and its short integral alone beats $\ell^2/2$. Use $\ell$ smaller than all gaps on $K$, omitting that condition if $K$ is empty. Choose $\delta>0$ below the positive minimum on this segment, the two end regions $|D|\ge M/2$ and the compact set of shortened paths down to $\ell$ from $K$.

Consider $E_\delta=\{U\ge\delta\}$ in the box. Near $U=\delta$ the face checks supply a nonzero gradient component with room to move in its own direction at every point. Clamping a short gradient step to the box therefore increases $U$ by at least a uniform positive constant times the step size there. This follows by a finite cover and the uniform first-order estimate, since no coordinate contributes negatively to the first variation. As in AS §5, keep the third component $J$ and blend the other two components toward $(T/2-y,T-h)$ in the end regions, reaching that vector on $D=\pm M$. There $U$ is already strictly above $\delta$. The resulting small clamped steps preserve $E_\delta$ and give a homotopy from the identity. Initial clamping followed by a step proportional to the positive part of $\delta-U$ gives a neighborhood retraction.

Every component of this compact Euclidean neighborhood retract has a maximum above the level, hence meets an end face or $K$. All of these join the same horizontal segment. There is no bounded complementary component, since it would give an interior minimum below $\delta$. Thus [Alexander duality](https://metaphor.ethz.ch/x/2024/fs/401-3002-12L/notes/all_notes.pdf#page=94) gives $\chi(E_\delta)\le1$, using the same finite-dimensionality argument as AS §5.

On the other hand the [Lefschetz–Hopf theorem for compact ENRs](https://www.tmna.ncu.pl/static/published/2017/v50n2-10.pdf) gives the Euler characteristic as the fixed point index of the clamped step. Each end contributes one from its tangential contraction. At the top the normal coordinate is clamped to $T$ on a neighborhood of $K$ for the fixed step, and identity minus the tangential map is a positive multiple of $(q,-J)$ on that face. Freezing the normal coordinate contributes the positive sign. Thus the top contributes zero by (5) and (6). There are no other fixed points on this superlevel, yielding $\chi(E_\delta)=2$. This contradiction proves that some $(T,h,D)\in K$ has $U(T,u,D)\le0$ at a positive $u\le h$.

Let $\epsilon$ decrease to zero at fixed $T$ and take a convergent subsequence of these witnesses, including $\alpha$. The failed gap $u$ cannot tend to zero by the uniform short-integral estimate on $[T/2,3T/2]$. The larger input depth tends to $T$. The inner equation and nonnegative $A,B$ persist. The genuine-depth check still applies and $p=0$ would give a square. For limiting $D>0$ one has $\alpha\to0$ and for $D<0$ one has $\alpha\to1$. This proves (2) and (3), including the strict outer inequality and the possible tied case.

## 4. The common fall and recovery

Let $j(v)=f(s-v)+g(t-v)$, so $j(0)>h=j(h)$. Write $I(u)=\int_0^u j(v)\,dv$. Equation (2) gives $I(u)\le(u^2-d^2)/2$. With $c=\sqrt2-1$ one has
$$
  2u[h-c(h+d)]-(u^2-d^2)
     =(d-cu)^2+2u(1-c)(h-u)\ge0.
$$
Since $j(0)>h$, continuity and the integral inequality give a $z\in(0,u)$ with $j(z)<h-c(h+d)$. Otherwise the strict inequality near zero in the opposite direction would make the integral too large. Subtraction from $j(h)$ and from $j(0)$ gives (4).

For the stronger rise estimate let $b=(\sqrt5-1)/2$. If $j(0)-j(v)\le b(v+d)$ on all of $[0,u]$, integration and $j(0)>h\ge u$ give
$$
  2I(u) > 2u^2-bu^2-2bdu
         = u^2-d^2+(d-bu)^2 ,
$$
since $b^2+b=1$. This contradicts (2), so some $0<w\le u$ satisfies $j(0)-j(w)>b(w+d)$. The two offsets $z,w$ need not coincide.

## 5. Adding the bounds over all smaller scales

The common interval for the falls in (4) starts at $a=\min(s,t)-h>0$ and ends at $T$. Its length is $h+d$. The two separate decreases in (4) are bounded in sum by $N(T)-N(a)$ when variation is finite. This remains true if one term is negative, since each individual decrease is at most the corresponding negative variation. Similarly, using $a'=\min(s,t)-w$ gives $P(T)-P(a')>b(T-a')$. These bounds apply at **every** sufficiently small $T$, each time with a preceding depth.

Fix any sufficiently small $S$. For either bound write $V$ for the cumulative variation and $k_0$ for the corresponding constant. Infinite $V(S)$ already gives the desired conclusion. Otherwise $V$ is continuous on $[0,S]$ by continuity of both arms. For instance total variation to a point is left continuous by approximating with a finite partition and moving its final endpoint. Applying the same argument from the right and using additivity gives right continuity. The positive and negative variations are half the sum or difference of total variation and net change. Finiteness of either one implies finiteness of the other on this interval.

Minimize $V(T)-k_0T$ over $[0,S]$. At any positive minimizer, the preceding depth just constructed gives a strictly smaller value. Thus zero is the only minimizer and $V(S)>k_0 S$. This proves (1). In particular an occasional steep spike cannot account for the obstruction if the cumulative falls or rises stay too small.

A finite-variation assumption can also be avoided in a local test. If there are arbitrarily small $T$ for which every $0<a<T$ has
$$
 \sup_{a\le i\le j\le T}(f(i)-f(j))
 +\sup_{a\le l\le r\le T}(g(l)-g(r))\le c(T-a),
$$
then (4) is impossible. The analogous statement with upward differences and $b$ follows from the stronger rise estimate. These tests use just one drop or rise per arm per interval.

## 6. A separate restriction on simultaneous records

A past record of $f$ at $a$ means $f(y)\le f(a)$ on $[0,a]$. A future minimum at $a$ means $f(a)\le f(y)$ on $[a,L]$, where $L$ is a fixed small chart endpoint. Both kinds occur arbitrarily near zero. For future minima, minimize on $[\epsilon,L]$ and use strict positivity away from zero as $\epsilon\downarrow0$.

At the same active tip the following three restrictions hold for all sufficiently small positive depths.

1. The two arms cannot have a shared past record.
2. They cannot have a shared future minimum.
3. Even a past record of one arm and a future minimum of the other are forbidden when they obey the matching and order conditions below.

### Past records and exact equal drops

On the outer marks $(s,t)$ use $h=f(s)+g(t)$ and the angle lift of $(A,B)$ from AS §3, now written $\theta(s,t)$. With $t$ fixed and small, it starts in quadrant II at $s=0$ and ends in quadrant IV plus $2\pi$ at a fixed outer $s$. Along $t=0,s>0$ the lift extends in $(-\pi/2,0)+2\pi$ by the endpoint signs and connectedness. On the line $s=a$ of a past record of $f$, for $0\le t\le a$ we have $A\ge a-t$. Therefore $\theta(a,a)\in[3\pi/2,5\pi/2]$. For a past record of $g$ at $b$, use $t=b,\ 0\le s\le b$ and $B\ge b-s$ to get $\theta(b,b)\in[0,\pi]$. These intervals are disjoint.

Between any two such records, one of each type of arm, the diagonal lift must pass through $5\pi/4$. At some depth $y$ strictly between them, with $H(y)=f(y)+g(y)$,
$$
       f(y-H(y))-f(y)=g(y-H(y))-g(y)>0 .                     \tag{7}
$$
The shifted depth is positive by the zero extension. Thus the two drops are exactly equal and occur over the same unshifted interval. Their magnitude is not controlled by (4), whose witness may differ.

### Transferring the degree to the inner marks

Here we instead prescribe $(r,x)$ and $h=f(r)+g(x)$, with $s=r+h,\ t=x+h$. We show that the degree of $A$ in increasing $r$ on $B<0$ at small fixed $x$ is still one.

Take $R>0$ with $3R<L$ and $T>0$ sufficiently small with $T<\min(R,R-f(R))$. For $0\le\lambda\le1$ put $x=T-\lambda h$ and use coordinates $(r,h)$ on $0<r<R,\ 0<h<2R,\ x>0$. Count the zeros of
$$
     (A,N_\lambda),\quad
     N_\lambda=h-\lambda [f(r+h)+g(x+h)]-(1-\lambda)[f(r)+g(x)]
$$
on the part where $B<0$. At a root with $B\le0$,
$$
 f(r+h)+g(x+h)-f(r)-g(x)=A+B\le0 ,
$$
so $h\le f(r)+g(x)<r+x$ for positive $r,x$. The edge $h=2R$ is excluded. At $r=R$ we have $A\ge R-T-f(R)>0$. At $x=0$ with $h>0$, $A=f(r+h)+r-f(r)>0$. At $r=0$ with $h>0$, $B=g(x+h)+x-g(x)>0$. At $h=0$, $x=T$ and $N_\lambda<0$. A root with $B=0$ in the interior gives a square. Thus the moving degree is invariant by excision on compact parameter bands.

At $\lambda=1$ use the shear $(r,h)\mapsto(s,h)=(r+h,h)$, then eliminate $h$ in $h-f(s)-g(T)$ with coefficient one. This recovers the outer degree. All its selected roots are included for $T$ small, since AS §2 gives positive inner depths and uniform convergence of the outer roots to the tip. At $\lambda=0$ the second equation eliminates $h$ directly with coefficient one, giving the claimed inner degree.

For these inner inputs the vector starts in quadrant II at $r=0$ and on the axis $x=0,\ r>0$ it lies in quadrant IV. For example, on the latter axis $B=g(f(r))-r<0$ and $A>0$. Therefore the same lift argument applies, using the inner degree. A future minimum of $f$ at $r=a$ gives $A\ge a-x$ for $0\le x\le a$. A future minimum of $g$ at $x=b$ gives $B\ge b-r$ for $0\le r\le b$. This proves the second restriction. It also gives a second exact equal-drop condition between any two of these future minima,
$$
       f(y)-f(y+H(y))=g(y)-g(y+H(y))>0 .                     \tag{8}
$$
The two depths in (7) and (8) need not agree.

### A past record matched to a future minimum

Suppose $a$ is a past record of $f$, $b$ a future minimum of $g$, and
$$
 \begin{aligned}
     a-f(a)&=b+g(b),\\
     s-f(s)&\le a-f(a) &&(0\le s\le a),\\
     x+g(x)&\le b+g(b) &&(0\le x\le b).
 \end{aligned}                                                 \tag{9}
$$
These conditions are impossible at sufficiently small $a,b$. The last two order tests are explicit extra assumptions. In particular the first line alone does not give the assertion.

To prove this, work with mixed inputs $(s,x)$ by putting
$$
      2h=s-x+f(s)+g(x),\qquad t=x+h,\quad r=s-h .
$$
Then $A=h-f(r)-g(x)$ and $B=f(s)+g(t)-h$. The extensions handle negative arguments. If $h\le0$ then $B>0$ off the origin. A simultaneous zero with $h>0$ has $r>0$ in the interior by the cone check in AS §2 and gives a square. At $x=0,s>0$ one has $h=(s+f(s))/2>r$ and $A>0$. At $s=0,x>0$ one has $h<0$ and $B>0$.

For fixed sufficiently small $s>0$ the degree of $B$ on $A<0$ in increasing $x$ is one. Indeed for the outer map this is the degree in increasing $t$ by exchange of the two arms. Append the equation $h-f(s)-g(t)=0$ after $B=0$, use the orientation-preserving shear $(t,h)\mapsto(x,h)=(t-h,h)$, and add $B$ to that equation. It becomes $2h+x-s-f(s)-g(x)=0$, with positive elimination coefficient two. This preserves the sign of the degree. For clarity, one may excise to neighborhoods of the selected joint roots in these changes. Every mixed root selected by $B=0,\ A<0$ satisfies the original outer equation as well. By the exchanged cone check it has $r,x>0$, hence $h<s$. As $s\to0$ the equation $g(t)\le h<s$ forces $t\to0$ uniformly on the fixed chart, and $0<x<t$. The outer selected roots have the same properties. Thus no selected roots are lost between the fixed outer and mixed cut intervals.

Lift the angle of the mixed vector on a small closed quadrant with the origin removed. On $x=0$ normalize it to $(-\pi/2,\pi/2)$. On $s=0$ it belongs to $(0,\pi)-2\pi$ because the just-computed positive degree of $B$ on $A<0$ counts one net clockwise crossing of the west direction. At $s=a,\ x\le b$ we have $h>0$ and $2D=x+g(x)-(a-f(a))\le0$, so $A\ge0$ by the past record. At $x=b,\ s\le a$ we have $2D=b+g(b)-(s-f(s))\ge0$. For $h\ge0$ the future minimum gives $B\ge0$ and for $h<0$ we already have $B>0$. The first edge forces the lift at $(a,b)$ into $[-\pi/2,\pi/2]$ while the second forces it into $[-2\pi,-\pi]$. This proves the contradiction. The same result holds with the roles exchanged.

## 7. Tests against examples

### Two arms with arbitrarily steep alternating peaks

Start both graphs at the baseline $y/1000$ for $0\le y\le1$. Let $a_n=2^{-n}$ for $n\ge1$. Add to $f$ for even $n$, and to $g$ for odd $n$, one symmetric triangular peak centered at $a_n$ with added height $0.08 a_n$ and half-width $a_n^2/1000$. The supports are disjoint. Both graphs are continuous at zero and stay strictly inside the cone.

Neither arm satisfies any of the four tests in AS §1 on an initial interval. The slopes of the rising sides tend to infinity. The baseline and peak ratios are $0.001$ and $0.081$, far outside the required relative range. The left base and peak of each triangle violate both alternatives of the fourth test. No positive depth sufficiently near the tip is a common past record, since at least one graph is on the baseline and that graph has a smaller-depth peak at depth at least one quarter as large.

On $[0,S]$ the total falls are at most the sum of the added heights of the peaks whose supports meet this interval. Every such center is at most $S/0.999$, so the geometric series gives
$$
                          N(S)\le0.16 S/0.999<0.161 S .
$$
This violates (1). These local data therefore pass the new criterion even with alternating peaks on both arms. The other candidate tips on the full Jordan curve must still be checked.

### Why two intervals with low averages alone do not suffice

Here is a square-free pair of local arcs satisfying the earlier scalar average deficits simultaneously at arbitrarily small common scales. It illustrates why (2) used the additional inner height identity. It is not a counterexample to the Jordan curve conjecture.

Let $a_n=16^{-n}$ for $n\ge0$ and let $f=g$ be the continuous piecewise linear interpolation through
$$
              (a_n,a_n/4),\qquad (63a_n/64,a_n/32)
$$
with value zero at zero. The function is strictly increasing, since the preceding peak on the smaller scale has height $a_n/64<a_n/32$. All knots are strictly inside the cone. At $s=a_n$ and $u=h=a_n/4$ the mean over $[s-u,s]$ is at most
$$
                 a_n/32 + (a_n/64)(a_n/4)/u
                     =3a_n/64=3 f(s)/16 .
$$
This gives the $0.502$ ratio and $0.23h$ shortfall of AS on both arms. Yet the local union $(s,\pm f(s))$ has no square. Three vertices on either graph are impossible, since two perpendicular sides cannot both have slopes of the same strict sign. If the origin is a vertex then one graph contains at least three vertices. Otherwise two vertices on either side of the horizontal axis must be adjacent since the axis separates the pairs. The resulting opposite sides have opposite slope signs, contradicting parallelism. Here $N(S)=0$, and (4) correctly excludes this pair from the new obstruction. No inference of an actual three-vertex placement is made from these scalar inequalities.

## 8. What remains

The shared depth resolves the mismatch between separately chosen support cuts for this variation argument. It leaves an explicit obstruction. At one tip a hypothetical counterexample has to sustain (2)–(4) for every small cutoff, both equal-drop conditions (7) and (8), and the record exclusions, while keeping the two original local degrees. The different constructions can select different configurations. In particular the equality of drops in (7) need not occur at the offset in (4).

One next step is to test the matched diagonal entries against the common fall and recovery. In (2) the outer signed change is positive while (7) and (8) give negative changes. A proof would need a connected set preserving a zero of one of $A,B$ and allowing the other to change sign, or a different obstruction to their coexistence. Merely interpolating the sum $A+B$ cannot provide the two equalities. Moreover (1) is compatible with unbounded variation. No argument here removes the supporting rays or the local graph hypothesis.

**Verification boundary.** In the supplement, PairedCuts states (2) for every positive cutoff up to $S$. The topological derivation of this fact is on paper. From it Lean verifies the common offset argument, the rise bound and the accumulation step for arbitrary continuous functions controlling the increments. The identification with classical positive and negative variation uses the elementary variation facts in §5. Lean also verifies the algebra behind several box faces and degree transfers. The global winding, local degree, clamped step index, smooth maximum limit and the lifted-angle continuations remain on paper. The examples in §7 are elementary paper checks. The complete result has not been independently refereed.
