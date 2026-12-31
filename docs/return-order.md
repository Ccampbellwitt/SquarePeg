# Strict global ordering at the shared return

December 30, 2026

**Conditional paper theorem.** Retain all hypotheses of
[the return iteration](return-iteration.md), including the positive
216° tip $P$, square exclusion, prescribed degree transport,
original carrier without upper escape, distinguished exterior probe
and compact reverse connections reaching the fixed comparison top.
Keep the order of the cap, top, threshold and seed choices.
The preceding iteration gives one upper-probe return $Z$, $z<p$;
every shrinking carrier sequence is lower and converges there.
There are also upper reverse visits tending to $z$.

On the indicated **entire original unions** the new conclusions are
$$
\begin{array}{ll}
I:&z<c_i<a_i,\\
E:&c_e-1<z<a_e<b_e,\\
R:&c_r-1<z<a_r.
\end{array}
$$
Near the upper end, the probe $C_e$ is strictly incoming while
$A_e,B_e$ are outgoing. Every shrinking carrier has outgoing
$C_i,A_i$. The positions of $B_i,B_r$ remain open.

## 1. Reversed diagonal and a new alternating comparison

In the strip of increasing lifted pairs $0<v-u<1$, use
$$
T_I=(b_i,c_i),\qquad F_E=(c_e-1,b_e).
$$
The second projection reverses the physical diagonal.
The pair sets are disjoint: coincidence would give the two distinct
apices on the same diagonal, completing a positive square.
The carrier lifts $c_i$ by the supporting cut; $b_i$
need not be positive.

Use the original lower carrier attachment near $P$ from
[the diagonal comparison](alternating-ends.md#2-the-starting-order-on-the-diagonal-cylinder).
Transform the probe attachment by $(b,c)\mapsto(c-1,b)$,
giving an **upper** attachment of $F_E$, with second coordinate
near $P$. An interfering carrier hit on this short transformed
path would be a small upper pair at $P$ (its third vertex is
also near $P$). Cap deletion and persistence exclude it
uniformly, since the retained carrier clusters are lower there.
Conversely interference of $F_E$ on the tiny carrier
lower attachment would be a small upper probe at $P$, likewise
excluded. Fix the tops and uniform thresholds before choosing the
short starting attachments as in the earlier cap arguments;
there is no circular dependence on upper clearance of a later seed.
The attachments themselves have separated lower/upper gaps.

Both projections approach $(z,z)$ on the lower edge. This
gives two comparisons.

**Incoming comparison.** Fix a compact carrier truncation with
an actual $b_i<z$ and $c_i$ strictly before the starting
windows. Attach a late $F_E$ visit to the lower edge at fixed
first coordinate $q_e=c_e-1$, with the entire short segment
missing the fixed compact carrier and landing strictly between
$b_i$ and the carrier start. Take a compact connected probe
truncation containing that visit and its upper attachment.
Close $T_I$ down to $(b_i,b_i)$ at fixed first coordinate.
The cyclic boundary order is the test foot, probe low,
carrier bottom start, probe top start. Alternating compact
connected crossing forces an intersection. The upper attachment
has second coordinate near $P$ and misses the test; the low
attachment has first coordinate different from $b_i$.
Thus the intersection is an actual probe:
$$
      c_e-1=b_i,\qquad b_i<a_e<b_e<c_i.                 \tag{1}
$$
The connected scalar lift of
[the prior comparison](return-iteration.md#2-keeping-a-connected-comparison)
works over a compact connected subfamily with these strict input
bounds, choosing one sufficiently late probe attachment.
When the source shrinks, so does the replacement: its compared
marks lie in the source's shrinking interval.

**Outgoing comparison.** Given $F_E=(q_e,b_e)$ with
$z<b_e$ strictly before the starting windows, close to the
lower edge at fixed second coordinate. Attach a late carrier
visit to the lower edge at fixed second coordinate strictly
before $b_e$, missing the fixed compact probe. The carrier
now joins bottom landings on opposite sides of the test foot
and the probe starts at the top. Alternation forces an actual
carrier intersection
$$
            c_i=b_e,\qquad q_e<b_i<c_i.                \tag{2}
$$
The target added paths have different second coordinates from
the test. This comparison also works over compact connected
subfamilies and preserves local shrinking when the source shrinks.

## 2. Finite descent with a moving observer

Suppose a carrier has $c_i\le z$. Then $b_i<c_i\le z$,
so (1) gives a probe with $b_e<c_i\le z$.
Use the side strip $E_V=(a_e,b_e)$, $I_S=(c_i,a_i)$,
whose starting bottom attachments are ordered $E_P,I_P$.
Fix the compact probe truncation and choose a late $I_S$
attachment near $z$, strictly after $a_e$, holding its first
coordinate fixed and missing the probe. Close $E_V$ at fixed
first coordinate $a_e$. The order of the feet is
$a_e,I_{\rm low},E_P,I_P$; the endpoints alternate.
Each added target segment has a first coordinate different
from $a_e$. The actual intersection is a new carrier
$$
                  c_i'=a_e<a_i'<b_e<c_i.              \tag{3}
$$
In particular $c_i'<c_i$. No monotonicity of physical
radii is needed.

After the first replacement fix $v=c_i'<z$.
Every subsequent probe has $b_e<c_i\le v$. These probes
have a uniform positive side floor: otherwise a shrinking
subsequence would contradict exclusion of the lower return,
exclusion at the supporting cut, or the unique upper limit
at $z$. Uniform continuity of the boundary chart gives one
$\delta>0$ with $b_e-a_e\ge\delta$ on these probes.
Equations (1) and (3) imply
$$
                     c_i-c_i'>b_e-a_e\ge\delta .
$$
The new carrier remains below $v$. Repeating would force
$c_i$ to become negative, though $c_i>0$ on the carrier
lift. Thus **$c_i>z$** globally. This is a finite positive
gap argument, not a limiting square at zero size.

## 3. Strict probe and reverse orders

If a probe has $a_e\le z$, repeat the side comparison with
a late $I_S$ closure at fixed first coordinate $c_i>z$
by Section 2. The alternating order is
$a_e,I_{\rm low},E_P,I_P$. The actual hit would have
$c_i=a_e\le z$, contradiction. This excludes equality
also. No bound on $b_e$ is needed since the target added
segments have first coordinates different from $a_e$.
Hence **$z<a_e<b_e$** globally.

For the strict left bounds, shift the E/R side strip to
$(q,a)=(c-1,a)$. The previous lower starting paths are now
upper paths ordered E before R by increasing second coordinate;
their first coordinates are negative. Upper visits now approach
the lower edge at $z$. If E has $q=z$, let $x=a_e>z$.
Close its pair to $(x,x)$ at fixed last coordinate.
Attach a late shifted R visit to the bottom at fixed last
coordinate near $z<x$, missing the fixed compact E.
Cyclic order is R low, $x$, R upper start, E upper start.
An actual R hit in the test segment must have $q_r>z$,
contradicting the earlier weak bound. The test has first
coordinate at least $z>0$, so misses the negative-first-coordinate
upper paths; the low attachment has different last coordinate.
Similarly in the shifted diagonal strip $(q,b)$ the upper
order is R before E. If R has $q=z$, close at fixed
$x=b_r>z$ and use a late E bottom attachment. Alternation
forces an actual E hit with $q_e>z$. Thus **$q_e<z,q_r<z$**.

Finally if $a_r\le z$, use the shifted side strip with top
order E before R and choose a late E bottom closure at fixed
$a_e>z$ near $z$. Close R at fixed last $a_r$. The cyclic
order is R test, E low, R top start, E top start. An actual
E hit would have $a_e=a_r\le z$, contradiction. The target
top path has second coordinate near $P$, and the late
bottom path has second coordinate strictly greater than $z$;
neither can meet the test. Hence **$a_r>z$**.
This does not assume uniqueness of all upper reverse limits.

## 4. Scope and next route

The named carrier branch of [the locally square-free spiral
germ](return-chord.md#4-local-common-end-model) has incoming $C_i$;
it cannot be the original global carrier by Section 2.
The adversarial assignment reported a full outward interval
enumeration on that pitch -30, phase $3609/2000$ germ:
1,760 normalized roots, 6 with the I labels, 11 with E
labels, 6 with R labels. All labeled I roots reportedly have
incoming $B,C$. The executor disconnected before the extra
root script and brackets could be integrated or independently
replayed. This reported stronger computation is pending recovery.
The paper theorem does not use it.

For an arbitrary common end, a carrier with $b_i<z$ now
forces a strictly straddling probe by (1):
$$
                 b_i=q_e<z<a_e<b_e<c_i<a_i .
$$
At a fixed outgoing observer, (2), the side strip and the
shifted E/R strip give several exact fibers. A strict cycle
through both sides of that observer is not established.
The auxiliary X-class transport is an alternative: its
315° turn at C is impossible on a fixed-C segment whose
intervening arc stays in a first-hit disk, but charge may
escape through another lifted row or earlier limit.
Connecting its diagonal and flipped-side weights and excluding
those escapes remain tasks.

[Lean](../SquarePeg/ReturnOrder.lean) formalizes bounded
strict descent, the order consequences of the comparison
hypotheses and reversal of the diagonal prediction.
The attachments, geometric noncollapse and degree inputs
are paper arguments. The lead and Euclid independently checked
the descent and strict-order argument; Erdős checked the reversed
diagonal attachment and incoming comparison, and reported the
germ enumeration; Gauss explored independent X transport.
Ten roles were combined into four assignments, without a
complete re-audit of the original signed degree. The unrestricted
theorem, original carrier upper escape, removal of the 216°
starting model and full formal degree transport remain open.

**Recovered independent interval replay (December 30).** The executor replay isolated 1,760 roots on the pitch -30, phase 3609/2000 germ, 161,168 interval cells and zero unresolved. The C/A-arm blocks are 409,451,443,457. The label/order counts are I BCA 6, upper I CAB 0, E ABC 14/CAB 11, R BAC 3/CBA 6. [Standalone replay](../research/common_end_all_roots.py) records the interval algorithm, with output path and expected-count assertions added after the successful scratch run. Normalize |C|=1, t=log|A|. For t<-10, B=-iC(1+epsilon), and for t>10, B=(1+i)A(1+epsilon), with |epsilon|<10^-4 in both tails. The unperturbed phase distances from 2 pi times an integer exceed .2 and .4 respectively; the perturbation in phase is below .0062. Thus neither tail has roots. The finite-cell derivative and central collapsed-root removal are in the script. This is independent numerical interval evidence for that specific germ, not a theorem about arbitrary folds or a substitute for the global comparison.
