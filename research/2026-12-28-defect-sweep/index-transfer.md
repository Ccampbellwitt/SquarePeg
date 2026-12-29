## Moving the index from the outer to the inner marks

**Lean proof.** Use the continuous cone profiles of the paired-depth chart. Suppose the outer field is nonzero throughout the punctured chart of depth $L$. For $0<R$ with $3R\le L$, the inner field on the chart of depth $R$ is also nonzero. Indeed at inner marks $r,x$ the retreat $h=f(r)+g(x)$ gives outer marks at most $3R$. Vanishing of both changes would give $h=f(r+h)+g(x+h)$ and an outer zero.

To compare normalized indices, take the cut $a=Rv$, $b=R(1-v)$, $0\le v\le1$. For $0\le u\le1$ put $s=a+uh$, $t=b+uh$ and use the scalar equation

$$N=h-(1-u)(f(s)+g(t))-u(f(s-h)+g(t-h))=0.$$

The sign of $N$ is negative at $h=0$ and positive at $h=3R$. At any root, $uh\le R$ and $A=0$ requires $a,b>0$. If $A=B=0$, the two height sums coincide and $N=0$ makes the point an outer zero. The signed grid count of $(-A,N)$ restricted to $B<0$ therefore stays fixed. At the two ends of the homotopy, the root equation prescribes exactly the outer and inner retreats. Each end count is $-2\pi$ times the corresponding normalized index. This proves equality without selecting a continuous root through intermediate cuts.

The main declarations in `PairedDepthsGridTransfer.lean` are `same_index`, `inner_index_from_outer` and `transfer_corners`. In `PairedDepthsOneLift.lean`, `three_at_cut_of_outer` applies the last result at $R=2T$ for $6T\le L$. The hypothesis of a separate inner lift is removed. Establishing the initial outer lift and the failed smooth cuts from geometry remains open in Lean.

## A connected negative family with a diagonal witness

**Paper argument.** On the inner chart write $h=f(r)+g(x)$, $s=r+h$, $t=x+h$, $D=x-r$, and let $\theta(r,x)$ be the inner corner lift. Fix $0<a<b\le R$, with $a$ a future minimum of $f$ and $b$ a future minimum of $g$ through depth $3b$. Such pairs exist arbitrarily close to zero by continuity and strict positivity away from zero. On $a\le\max(r,x)\le b$ use the continuous scalar

$$\Phi=\max(\pi-\theta,\min(3\pi/2-\theta,D)).$$

On $r=0$ the lift is below $5\pi/4$ and in quadrant II modulo $2\pi$, so $\Phi>0$. On $x=0$ the lift is above $5\pi/4$ and in quadrant IV modulo $2\pi$, so $\Phi<0$. Parametrize each cut $\max(r,x)=m$ from $(0,m)$ via $(m,m)$ to $(m,0)$. The connected zero-set projection theorem applied to this rectangle gives a compact connected set of zeros meeting both end scales. No axis belongs to it. On this set $\pi\le\theta\le3\pi/2$, so $A,B\le0$, $p=A+B<0$, $q=0$. For $D>0$ we have $\theta=3\pi/2$, hence $A=0$. For $D<0$ we have $\theta=\pi$, hence $B=0$.

At $m=a$, either $x>r$ or $r=a$ and $A=f(s)-f(a)+a-x\ge0$. Both force $\theta=3\pi/2$. At $m=b$ the analogous argument gives $\theta=\pi$. Therefore this very set contains a point with $\theta=5\pi/4$. It has $D=0$, $r=x$, $s=t$, and $f(r)-f(s)=g(r)-g(s)>0$. The same connected set covers all outer cutoffs $\max(s,t)$ between $3a$ and $b$ whenever $3a\le b$, since $0<h<2m$ and $\max(s,t)=m+h$. The placements never collapse, as the retreat is positive on this compact set.

The shared family couples an inner diagonal drop to switching contacts on a range of outer cuts. It stays entirely on the negative side. The positive exits may still belong to separate components, and a tied negative placement need not have three boundary vertices.
