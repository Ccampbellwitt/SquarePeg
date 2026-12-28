# Paired depths and shared oscillation constraints

**Status:** component implications checked in Lean, with a paper-level geometric bridge. The full Square Peg Conjecture is open.

At an active conical graph tip of a hypothetical square-free Jordan curve, under the supporting-ray and graph assumptions of the paper, the new argument claims a common depth cutoff for a failed shortening of the two arm intervals. This avoids matching witnesses chosen by two independent support cuts. Under the explicit common-cut premises in Lean, the combined cumulative negative variation must exceed (√2−1)T and the positive variation must exceed ((√5−1)/2)T at every sufficiently small depth T.

The earlier all-shifts argument also has four paper-level sufficient tests with Lean component estimates. The latest work adds conditions separating past records and future minima of the two arms. The global winding, selection of a nonzero local index and existence of the smooth failed cuts remain paper arguments. The existing main-branch theorems on local projection, graph tips, peaks/drops and widths are independent results and remain in force.

## December 28 Lean checkpoint

Write $D=t-s$, $r=s-h$, $x=t-h$, $p=f(s)+g(t)-h$ and $q=h-f(r)-g(x)$. The two changes $A=f(s)-f(r)-D$ and $B=g(t)-g(x)+D$ satisfy $A+B=p+q$. The results below use continuous cone profiles and the explicit assumptions of the individual theorems.

- **Outer index.** `outer_dichotomy` gives a normalized index of zero or one for the nonvanishing outer field. Two ordered angular levels would produce a continuum of pairs violating one of three running records. The signed grid count and suspension bounds are separate lemmas. The later transfer theorem below supplies the inner index on a smaller chart.
- **Equal drops.** With the outer lift, `joined_drops` puts both diagonal equations on a compact connected set of pairs $0<r<s$ with $f(r)-f(s)=g(r)-g(s)>0$. One pair satisfies $s-r=f(s)+g(s)$ and another satisfies $s-r=f(r)+g(r)$. The intermediate pair in `mixed_drop` satisfies both mixed equations strictly between the two sums. The same graphs also support the peak and integral estimates in `profile_tests`.
- **Shared depth.** At fixed $T=\max(s,t)$, `negative_cutoff` gives a separate connected family from $p=0$ to $q=0$, with $A=0$ for $D>0$ and $B=0$ for $D<0$. Under both angle lifts, differentiable primitives and the smooth failure hypotheses, `three_at_cut` gives arbitrarily small cutoffs with two distinct positive exits and one negative placement. Here the sign refers to $p$. All three satisfy $q=0$ and the same contact rule.
- **Missing contact.** A connected set satisfying `CommonLevel` and spanning both signs of $p$ would yield a square by `square_of_common_level`. At $D=0$ the condition $AB\geq 0$ is needed to exclude cancellation. The shared cutoff does not furnish this connected set. In fact `split_exits` separates the two positive exits in the nonnegative inner locus on a closed depth band.

## Update on December 28

[The new checkpoint](defect-sweep.md) includes the [grid transfer](../SquarePeg/PairedDepthsTransfer.lean). With continuous cone profiles the outer corner lift on $L$ supplies both lifts on $R$ when $0<R$ and $3R\le L$. The [one-lift corollary](../SquarePeg/PairedDepthsOneLift.lean) therefore gives the three placements under $6T\le L$ and the remaining smooth failure and primitive hypotheses. The [reflected secant theorem](../SquarePeg/PairedDepthsSecant.lean) is a separate alternative at one mean, conditional on two opposite-sign mixed roots. The derivation of those roots remains on paper.

## Sources

- [Main research note](../research/2026-12-27-paired-depths/SquarePeg_Paired_Depths.md)
- [All-shifts proof note](../research/2026-12-27-paired-depths/SquarePeg_All_Shifts.md)
- [Lean verification and research inventory](../research/2026-12-27-paired-depths/README.md)
- [Codex team handoff](codex-c4-handoff-2026-12-27-paired-depths.md)
- [Living roadmap](proof-roadmap.md)

The next proof obligation is to derive a common zero of the genuine placement residuals at positive size, coupling equal-drop diagonal witnesses and common-cut exits on the same graph pair. Extension beyond the supporting-ray and graph assumptions is also open.
