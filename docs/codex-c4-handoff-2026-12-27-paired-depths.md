# Codex research handoff — paired-depth route (2026-12-27)

**Goal remains open.** Prove the Square Peg Conjecture for every planar Jordan curve, with a nondegenerate square. C4 remains the active general geometric obligation. This checkpoint adds a local route with extra hypotheses. It does not replace the existing protected-midpoint route or the independently verified local projection, sector, peak and width theorems on main.

## Start here

- [Paired depths and variation](../research/2026-12-27-paired-depths/SquarePeg_Paired_Depths.md), especially §§2–6 and §8.
- [All stationary shifts](../research/2026-12-27-paired-depths/SquarePeg_All_Shifts.md), especially the paper-level localization, integer degree, and clamped gradient index in §§2–5.
- [Research inventory and verification boundary](../research/2026-12-27-paired-depths/README.md).
- [Peak and drop theorems](../research/c4-height-peaks.md), [nested graph-tip theorems](../research/c4-nested-sweeps.md), and the [general C4 roadmap](proof-roadmap.md).
- [Earlier midpoint handoff](codex-c4-handoff-2026-12-14.md), retained for the original route.

The new component declarations live in namespace `SquarePeg.ArcReturn.PairedDepths`, in the flat `SquarePeg/PairedDepths*.lean` modules. Run `lake build` and `lake env lean scripts/lean/PairedDepthsChecks.lean` after changes.

## Precisely what we need to show

Under square exclusion, the newest paper argument localizes to an active conical tip under the stated supporting-ray conditions and a local graph assumption. Let the two absolute heights be continuous functions f,g, vanishing at zero, with 0 < f(y),g(y) < y on short initial intervals. Let s,t be outer depths, h a positive common retreat, D=t-s, r=s-h and x=t-h. Define

```text
A = f(s)-f(r)-D
B = g(t)-g(x)+D
p = f(s)+g(t)-h
q = h-f(r)-g(x)
W = integral_[r,s] f + integral_[x,t] g + (D²-h²)/2.
```

A genuine positive-depth placement with p=q=A=B=0 is a square. In the outer parametrization p=0 the signed local count is claimed to be k=1. At each sufficiently small cutoff T=max(s,t), a separate constrained exit gives q=0, p>0, A,B>=0 and W evaluated at some shortening u<=h is nonpositive. For nonzero D one of A,B is zero as specified in the paper. At D=0 this is not necessarily a triple contact. The two families may have different witnesses. Lean's `PairedCuts` packages the joint integral, inner equation and cutoff facts as hypotheses.

For the next substantive proof attempt:

1. Audit the paper derivation of k=1, the maximum-depth deformation and the ENR/fixed-point count. Formalize the smallest missing bridge possible and check the orientation signs. The existing Lean checks do not establish the Jordan-to-`PairedCuts` implication.
2. On the same active tip and same graph pair, couple the equal-drop diagonal witnesses of §§6(7–8) to a connected family preserving one of A=0 or B=0. Force the remaining residual to vanish at a positive scale. Retain genuine marks and prove compactness and boundary exclusions before using a degree or intermediate-value argument.
3. Try the existing `ProfileSteps.Leads`, `PeakSquare`, `DropIntegral` and `SectorSquare` results against the paired-cut constraints. Identify exactly how to transport between their chart parameters and this local graph framework. If there is no valid transport, record the gap.
4. Pursue the general C4 objective in parallel. This branch still requires supporting rays and both arms to be graphs. An arbitrary Jordan curve need not satisfy those assumptions.

## Guardrails

- The proved Lean estimates use explicit premises, including `PairedCuts` and continuous primitives. The use of Alexander duality, winding, degree, the clamped index and the deformation is paper-level. Do not use the restricted theorem as an unconditional Lean fact.
- Two low averages can coexist even on a square-free union of local monotone graph arcs. That example fails the genuine placement premises and k=1. Large variation alone does not give a fourth contact.
- Equality of residual sums, choices made on different depth cuts, and two-step returns do not yield a joint zero or an infinite chain. Maintain the same curve and actual marked configuration.
- The full geometric task is open. A numerical example, a conditional certificate or a contradiction for another special case does not close ROOT.

## Suggested team allocation

Follow the current ten-role team structure in [AGENTS.md](../AGENTS.md). Lead should integrate and track exact dependencies, Degree should audit k and the transfers, Connector should attack the common zero family, Turn should compare signs under the two orderings, Cusp should examine folded arms, Scale should examine positive-size compactness, Euclid should independently derive or refute the missing paired implication, Gauss should investigate the configuration-space/index argument, Ramanujan should seek a distinct route, and Erdős should test countermodels. A reviewer other than the author should check every major lemma. Preserve the earlier C4 branch and use only included or free resources.
