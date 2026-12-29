# Paired depths, exact action and the fourth contact

**The unrestricted Square Peg Conjecture is open.** The December 28 Lean results start with an angular hypothesis on one pair of conical graphs. They derive common-depth exits, connected families reaching prescribed actions and an alternative for two exact placements with shared outer marks. The general curve still has to supply the chart and the angular hypothesis. The family still has to yield a fourth contact.

## What the hypothesis says

Let $f,g$ be continuous on $\mathbb R$, zero at nonpositive arguments and strictly between $0$ and $y$ at $y>0$. Let $F'=f$ and $G'=g$. These are the hypotheses on the extended profiles used in Lean. Write $D=t-s$, $r=s-h$, $x=t-h$ and use $T$ for a prescribed cutoff. The actual maximum depth of a placement is $\max(s,t)$. The residuals and action are

$$
\begin{aligned}
p&=f(s)+g(t)-h, & q&=h-f(r)-g(x),\\
A&=f(s)-f(r)-D, & B&=g(t)-g(x)+D,\\
W&=F(s)-F(r)+G(t)-G(x)+(D^2-h^2)/2.
\end{aligned}
$$

They satisfy $A+B=p+q$. If all four residuals vanish, $0<h<\min(s,t)$ and the four graph marks lie on the actual curve, `graph_square` supplies a nondegenerate square.

The outer field evaluates $(A,B)$ at $h=f(s)+g(t)$. An outer `CornerLift` on a chart of size $L$ asserts nonvanishing and a continuous real argument with the horizontal and vertical axes on prescribed opposite sides of the southwest angle. `outer_dichotomy` allows index zero or one. The choice of the nonzero case on a chart of a Jordan curve remains a global problem.

## What Lean now derives

- **Index transfer.** `transfer_index` proves equality of the two normalized signed indices. `inherit_inner` supplies the inner lift on a positive chart of size $M$ with $3M\le L$.
- **Equal drops.** `joined_drops` puts both diagonal equations on one compact connected family of pairs $0<r<s$ with $f(r)-f(s)=g(r)-g(s)>0$. One pair satisfies $s-r=f(s)+g(s)$ and another satisfies $s-r=f(r)+g(r)$. `mixed_drop` supplies an intermediate pair.
- **Shared depths.** For $0<T$ and $12T\le L$, `forced_smooth_top` gives a failed shortening for each $0<\varepsilon<T$. The limit gives `forced_shared_exits` and `forced_paired_cuts` at every cutoff in $(0,T]$. The cumulative budget estimates `forced_falls` and `forced_rises` can therefore be applied under their additional budget hypotheses. Their linear constants are $\sqrt{2}-1$ and $(\sqrt{5}-1)/2$.
- **Three placements.** `forced_three` finds a cutoff strictly between $0$ and $T$ with two distinct positive exits and a negative placement. The sign refers to $p$. All satisfy $q=0$ and the same switch rule, $A=0$ for $D>0$ and $B=0$ for $D<0$, with $AB\ge0$ at a tie.
- **Exact action.** `forced_action_trace` places a compact connected family in a fixed positive depth band $[a,T]$. Throughout, $q=0$, $p>0$, $A,B\ge0$ and the switch rule holds. One point has cutoff $T$. A possibly different point satisfies $W=0$, and the family stays in $W\ge0$. More generally, the theorem allows small nonnegative action levels and continuous tests of the placement, with an explicit lower bound and prescribed top value. Each request may give a different family.
- **Two simultaneous tests.** In a common band $a\le\max(s,t)\le2T$, `forced_outer_trace` allows any continuous $\theta(s,t)\in[0,1]$ and an action request $R(s,t,h)$ bounded below by a small level $c\ge0$ and equal to $c$ when $\min(s,t)\le T\le\max(s,t)$. On a compact connected set, $q=0$, $p>0$, $A=\theta p$, $B=(1-\theta)p$ and $W\ge R$. The set reaches $W=R$ and contains a placement straddling $T$. The maximum-depth switch above is specific to the earlier family.
- **Identical outer marks.** `forced_share_alternative` considers all the exact contacts $W=R$ in this band. Either a connected subset joins $A=0$ to $B=0$, or there are two different retreats at exactly the same $(s,t)$ in two separated classes, with an ordered pair of shares $A/p$. The latter alternative includes the possibility of equal shares.
- **Same signed shift.** `forced_fixed_shift` gives a zero-action exit with the full retreat, two outer-gap roots using exactly its inner marks, and another placement with both inner marks strictly earlier, the same $D$ and $p=q=0$. At that earlier placement $A=-B\ne0$. `forced_stationary_interval` gives a whole connected stationary family covering nearby shifts. The sign of $A$ is constant there.
- **Arm tests.** `both_arms_oscillate` excludes the four local tests on either arm, including one-sided rise bounds and narrow sectors. For actual graph arms `square_or_index_or_oscillation` retains the zero-index alternative.

- **One fixed shift.** `forced_shift_passage` gives an interval on the inner equation covering every continuous share on the placement. The gap has one strict sign. The interval can leave zero action.
- **Equal diagonals.** `forced_diagonal_geometry` gives either a positive-gap placement with equal diagonals and negative dot product or a connected equal-diagonal family at nonzero shift that meets the two gap equations separately. At equal absolute gaps in this family, either the rectangle has unequal sides or the perpendicular diagonals have different midpoints.
- **Global components.** Under the winding and boundary inputs in `Localization.Setting`, Lean verifies a corrected phase strip. It also verifies direction selection with tip avoidance and a local comparison at index zero. The step producing index one remains open.

[Fixed shifts and equal diagonals](../research/2026-12-28-paired-depths-intervals.md) records the geometric implications and the localization hypotheses.

The [finite-grid proof](../research/2026-12-28-paired-depths-grid.md) and [angular shares and stationary windows](../research/2026-12-28-paired-depths-shares.md) explain the counts, the limiting argument and the remaining contact problem. Run `lake build` and `lake env lean scripts/lean/PairedDepthsChecks.lean` to check the development.

## What would force a square

A connected family satisfying `CommonLevel` at one cutoff and spanning both signs of $p$ would suffice by `square_of_common_level`. Another sufficient condition is a connected family with $p=q=0$ and opposite signs of $A$, by `square_of_stationary_family`. `square_of_stationary_windows` gives one sufficient pair of endpoint height bounds on a connected family of earlier windows. The two separated classes at a common outer pair need not represent opposite inner angles. These criteria require genuine marks on the same curve. Sharing a cutoff or a shift does not supply the required connectedness. The two positive exits can even be separated inside the nonnegative inner locus in a closed band.

## A second index argument

[The defect sweep](defect-sweep.md) includes the [grid transfer](../SquarePeg/PairedDepthsGridTransfer.lean). With continuous cone profiles the outer corner lift on $L$ supplies both lifts on $R$ when $0<R$ and $3R\le L$. The [one-lift corollary](../SquarePeg/PairedDepthsOneLift.lean) therefore gives the three placements under $6T\le L$ and the remaining smooth failure and primitive hypotheses. The [reflected secant theorem](../SquarePeg/PairedDepthsSecant.lean) is a separate alternative at one mean, conditional on two opposite-sign mixed roots. The derivation of those roots remains on paper.

## Earlier sources

- [Paired depths and shared variation](../research/2026-12-27-paired-depths/SquarePeg_Paired_Depths.md)
- [All-shifts argument](../research/2026-12-27-paired-depths/SquarePeg_All_Shifts.md)
- [Original research inventory](../research/2026-12-27-paired-depths/README.md)
- [December 27 handoff](codex-c4-handoff-2026-12-27-paired-depths.md)
- [Living roadmap](proof-roadmap.md)
