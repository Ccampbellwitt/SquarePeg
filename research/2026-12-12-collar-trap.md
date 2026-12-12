# One wound passage constrains every connected continuation near its tip

Paper-level C4 result extending [PR203 §5](2026-12-11-winding-turnaround-consolidation.md).
Compare the [oblique argument of PR206](https://github.com/Ccampbellwitt/SquarePeg/blob/257751772c9847dacc6f3db96ceac8660f07be84/research/2026-12-12-oblique-turnaround.md).
The same six-variable method appears there. Here the inward reach
is h/4, whereas PR206 allows a smaller phase threshold near the tip.
The [Lean file](../SquarePeg/CollarTrap.lean) checks polynomial identities and bounds.
The argument uses Poincaré–Miranda on a six-dimensional box.

Normalize the inner squared radius to 1. Write phase as
$P(z)=k(|z|^2-1)-\arg z$ with continuous real lifts on each path.
Take $0<h\le .01$, $kh\ge1000$. Suppose a genuine reference passage
has endpoint squared radii $1,1+h$, stays between them and satisfies
$|P|\le h^2/1000$. Backtracking is allowed.

**Claim.** If the curve is square-free, any genuine path starting at
the first endpoint and staying in $[1-h/4,1+h/5]$ in squared radius
satisfies $|P|<h^2$ with the initial lift matched.
Thus even a first exit forces net angular displacement of magnitude
at least $kh/5-1.001h^2$. The claim also applies to an exact affine
arm truncated to $h=1000/k$ when available.

## Proof

If the phase reaches either threshold, stop at the first such time.
Rotate each anchor to $A=r>0$, retaining its original lifted angle
for computing phase. Write $\phi=P(A)$ in the original frame.
Set $v=x-iy$, $B=r+v$, $D=r+iv$, $C=r+(1+i)v$.
For positive escape take $x=hX,y=hY$ with
$X\in[.19,.21],Y\in[.14,.16]$. For negative escape interchange
the two intervals. Let $b,d,c$ be the small arguments of $B,D,C$
in this rotated frame.

By squared-radius balance the increments at B,D,C are
$u=2rx+x^2+y^2,w=2ry+x^2+y^2,u+w$.
Since $.99\le r\le1.01$, the smaller exceeds $.27h$ and
the sum is below $.76h$ by `collar_box`. Thus all targets are
strictly inside the reference range. Also
$$
 \Im(BD\overline C)=(x-y)(r(x+y)+x^2+y^2).
$$
Its magnitude lies between $.009h^2$ and $.04h^2$.
Since $BD=rC+iv^2$, $.99\le |C|<1.02$ and $|v|^2\le .07h^2$,
the real part lies between $.9$ and $1.1$. Each argument has
absolute value below $.01$. Hence $\Psi=b+d-c$ has the escape sign
and $.004h^2<|\Psi|<.05h^2$ by the arctangent bounds.

Use three further independent parameters on the reference passage,
with phases $p_B,p_D,p_C$. Impose three equations matching their
squared radii to the targets. These have strict opposite face signs.
For the x and y faces impose
$$
 F=\phi+ku-b-p_B-2\pi m,\qquad
 G=\phi+kw-d-p_D-2\pi n
$$
equal to zero. Choose the lattice points nearest $2kht$ for the
respective interval midpoints $t=.20,.15$ (reversed for negative escape).
By `collar_face`, on the respective faces the increment term differs
from its central target by at least $.015kh\ge15$ in the required
direction. Rounding costs at most $\pi$, and all other errors together
are below $.02$.

Finally impose
$$
 H=\Psi-\phi+p_B+p_D-p_C=0.
$$
On the initial face the four phase errors total at most $.004h^2$,
and on the terminal face the threshold dominates. These signs are
strict and opposite for either escape. At the simultaneous zero,
$F+G+H$ matches C's phase modulo $2\pi$ by balance. With radii
matched, all three points therefore coincide with genuine contacts.
The side is at least $.19h$, a contradiction.

For the radial inner cap of PR203, phase travels from zero to $\pi$
within the collar. This removes the previous $kh^2$ growth requirement.
The [microscopic argument](2026-12-12-micro-cap.md) treats even smaller
gaps for exact arms with radial caps. Neither proof obtains this phase
accuracy or a radial cap from general paired winding.
