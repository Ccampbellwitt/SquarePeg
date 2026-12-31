# A common first endpoint on a fixed arc

December 30, 2026

**Conditional paper result.** Fix the carrier and the exterior probe of
[the degree comparison](exterior-probe.md), with its 216° starting
hypothesis and the assumption of no square. Suppose the carrier has no
upper shrinking sequence. Consider a lower end of the probe at $Z$
with a 45° limiting gap. By the comparison it is an end of the **same**
carrier. In the gap frame use $Z=0$, incoming directions $[45,\alpha]$
and outgoing directions $[\beta,360]$, with angles in degrees. Assume
$$
                       \alpha<\beta+45.                        \tag{1}
$$
Here $45\le\beta\le90$ by the [outgoing theorem](outgoing-limit.md).
In particular (1) holds throughout the range $\alpha<90$.
Use subscripts $i$ for the original interior carrier and $e$ for the
probe with exterior prediction.

There is a **fixed nondegenerate compact outgoing arc** $I$ off $Z$
and a compact connected set of pairs of actual configurations covering
that arc with
$$
      C_i=A_e=P'\in I,\qquad A_i=H,\qquad B_e=K .
$$
The two sides $|H-P'|,|K-P'|$ are bounded below by a common positive
constant independent of how low the starting configurations are taken.
The marks $X_i$ and the [earlier mark $R_e$](exterior-clearance.md)
can be retained. At every such pair,
$$
 Q_i=P'+i(H-P'),\qquad C_e=P'+i(K-P'),\qquad
                   |Q_i-C_e|=|H-K|.                            \tag{2}
$$
Consequently if the order of $H,K$ reverses on one such connected
set, the original family has fourth contact at positive side.
If the distance between the two endpoints approaches zero across
these sets on the fixed arc, compactness gives a square. Under square
exclusion a strict order persists on each set with a uniform distance
gap. The proof does not yet exclude this order.

## 1. An outgoing sweep for the probe apex

Take the compact trapped crossings used in
[the three-witness argument](exterior-clearance.md#2-obtaining-the-three-nearest-witnesses).
The order is $A<B<C$ on the probe, omitting subscripts in this section.
We show that the $A$ projection extends a fixed distance onto the
outgoing arm as the low end approaches $Z$, for a sufficiently small
fixed top and chart. Here distance can be measured by the maximum
of $|A|$ over outgoing $A$, using zero for an empty projection.

Suppose these maxima tend to zero on a subsequence. To keep a later
angular event from occurring at an even smaller size, put
$$
        M=\max(|A|,|B|,|C|).
$$
Take levels $r_j\downarrow0$ larger than both the low value of $M$
and twice the outgoing maximum of $|A|$ on crossing $j$.
At the fixed top side $s_0$ we have $M\ge s_0/2$. In $M\ge r_j$
take the component through a top configuration. It reaches $M=r_j$
by compact clopen separation, since the full crossing has a point
below that level. Thus these smaller crossings still have arbitrarily
low configurations and the same fixed top. On each one
$$
         A\text{ outgoing}\quad\Longrightarrow\quad |A|<M/2.     \tag{3}
$$

The three-witness argument still applies. In particular take a nearest
$A$ and a nearest $C$ on the same smaller crossing. The calibration in
[§§3–4 of the exterior proof](exterior-clearance.md#3-determine-the-actual-turns-in-the-exterior)
can be made with errors as small as needed for (1). More precisely,
choose a small angular margin, then a small chart and top. At each
fixed top the witnesses can be prescribed arbitrarily near $Z$ before
choosing the low point. If the alleged failure persists for arbitrarily
small tops, take a diagonal sequence of those choices. All marks on
the trapped charts then tend uniformly to $Z$.

At the nearest $A$ witness, $B/s\to1$ and $C/s\to i$.
Hence $B$ is outgoing, since the incoming directions omit zero
degrees. So is $C$. Now $B$ cannot hit $Z$ anywhere on this piece.
Otherwise $A$ is incoming and $C$ outgoing. The interior reading at
$B$ would require
$$
 \Theta_Z(A)=405+\Theta_Z(C)\ge \beta+45-o(1),
$$
whereas $\Theta_Z(A)\le\alpha+o(1)$. This contradicts (1).
Thus $B,C$ remain outgoing by connectedness and order.

Use the continuous representatives $b=\Theta_Z(B)+360$,
$c=\Theta_Z(C)+360$ in $[\beta-o(1),360+o(1)]$.
At the nearest $A$ we have $b-c=270+o(1)$. At the nearest $C$
we have $c=360+o(1)$ because this witness is outgoing, and hence
$b-c\le o(1)$. The intermediate value theorem on the compact
connected piece gives
$$
 b-c=180,\qquad C=-tB,\quad t>0 .
$$
At this configuration
$$
 A=\tfrac12(1-t-i(1+t))B,\qquad
 |A|^2=(|B|^2+|C|^2)/2 .
$$
The direction of $A$ lies strictly between $b-135$ and $b-45$.
Since $b=c+180$, this puts it in
$[\beta+45-o(1),315+o(1)]$, outside the incoming interval by (1).
Thus $A$ is outgoing and $|A|\ge M/\sqrt2$, contradicting (3).

This proves the outgoing sweep for sufficiently small fixed tops.
In particular the conclusion is stronger than a sequence of outgoing
points with sizes tending to zero. The preliminary restriction by $M$
is what preserves that distinction.

## 2. Fixing an arc with a uniform side bound

By (1), $\alpha<135$. Use [the choice of barriers](chord-sweep.md#7-excluding-incoming-exits-by-placing-the-outgoing-barrier)
on the original carrier. Its $C_i$ projection reaches a fixed
outgoing barrier from arbitrarily low choices. The probe $A_e$
projection of §1 covers a fixed outgoing interval as well.
Indeed an interval in parameter with one value tending to $Z$ and
another outgoing value of modulus bounded below covers every compact
subinterval of a sufficiently short punctured outgoing arm eventually.
The two fixed reaches may be different. The original connected lifts
can be retained through the restrictions, since their projections
are onto. Equivalently apply the exterior mark lift to the original
trapped crossings, with nearest witnesses as above.

Choose a still closer outgoing nearest mark $P_0$ strictly inside both
reaches, then a nondegenerate closed interval $I$ about it inside
their common range and off $Z$. We can take $I$ disjoint from
$L(\mathcal S)$, the compact low limit set of the carrier. Indeed
$P_0$ has an interior tangent disk and thus a limiting gap of at least
180°. This is impossible in that set by [the gap bound](nearest-winding.md).
The probe has no lower limit outside $L(\mathcal S)$ and its upper
limits have all directions by [the probe comparison](exterior-probe.md).
In fact only lower probe pieces are used here.

Any sequence of matched configurations over $I$ with a side tending
to zero would put a point of $I$ in the corresponding limit set, by
compactness and the square equations. This proves the common positive
lower bound over all choices using these two continuing families.

## 3. Matching without continuous root choices

Here is the needed topological argument. Let $D,E$ be compact connected
metric spaces with continuous real functions $f,g$ whose ranges both
contain $[l,h]$ strictly inside them. There is a compact connected set
of pairs with $f=g$ and common range $[l,h]$.

First obtain a continuum $E_0$ in $E$ with $g(E_0)=[l,h]$ by
[the crossing lemma](interior-excursion.md#4-a-return-with-a-connected-family-of-near-contacts)
applied to $g(y)-((1-t)l+th)$, then projecting the zero continuum.
For each $n$ choose a finite chain in $E_0$ with successive distances
below $1/n$ visiting a $1/n$-net. Such chains exist by connectedness,
since the points reachable by finite steps of this size form a
clopen set. Embed $E_0$ isometrically into the real continuous functions
on $E_0$ by $y\mapsto d(y,\cdot)$ with the supremum norm. Interpolate
the chain linearly as a path $p_n(t)$ there, interpolating the
corresponding $g$ values as $g_n(t)$.

The crossing lemma on $D\times[0,1]$ for $f(x)-g_n(t)$ gives a
compact connected zero set covering $[0,1]$. Take its image under
$(x,t)\mapsto(x,p_n(t))$. The closure of the union of these images
is compact, since the paths lie within $1/n$ of the compact embedded
$E_0$ and each single image is compact. Take a convergent Hausdorff
subsequence. The limit is connected and projects onto $E_0$ by
the net property. It satisfies $f(x)=g(y)$ by uniform continuity
of $g$ and the vanishing step sizes. This proves the assertion.

Apply this to the two compact lifted crossings with the boundary
parameters of $C_i,A_e$ as $f,g$. The selected interval is strictly
inside both parameter ranges for sufficiently low choices. This
retains the original separate coordinates, even if many triangles
give the same parameter.

## 4. The remaining comparison

On the matched set $H,K$ are both after the common point in the
fixed local cut. The difference of their parameters is continuous.
Its zero gives $H=K$, hence $Q_i=C_e$ by (2). The side lower
bound makes the four vertices distinct. Even across different such
sets the distance $|H-K|$ cannot tend to zero under square exclusion,
since the common point and both triples have a convergent subsequence
and (2) persists. The limiting square need not belong to one
preassigned finite truncation in this latter argument.

The [Lean source](../SquarePeg/DoubleProjection.lean) gives the
rotation identity, the matching criterion on a connected set,
and the side comparison at the opposite-direction event. The
actual sweeps, choice of interval, comparison of degrees and
continuum matching proof are on paper.

### Review record

Four assignments combined the ten research roles for this pass.
The lead developed the outgoing apex argument and the matching of
endpoints, checked the winding labels at the exterior corner and
wrote the algebraic certificates. The degree assignment derived
the common probe and its cutoff comparison, then checked the two
extreme projections independently. The geometry assignment checked
the exterior turns and derived the earlier mark estimate. The
record assignment derived [the support test](record-sector.md)
independently. The lead checked its sector signs and the interval
comparisons. The full separate reviewer rotation, independent
reconstruction of the earlier degree framework and a second
independent proof of this endpoint matching did not run.
