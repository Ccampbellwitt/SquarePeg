import SquarePeg.JumpLimits

/-!
# Which vertex sweeps a specified parameter arc?

The actual predicted point has a real parameter in the complementary
gap. The same formula gives the precise unwrapped location on the
high and low portions of the comparison, even at different tips.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Real

variable {γ : ℝ → ℂ} {a : Sectors γ} {j : Test} {p q : Plane}
  {K : Set Plane} {δ r : ℝ}

theorem Calibrated.seek (h : Calibrated a) {z : ℂ} {t : ℝ}
    (hz : z ∈ range γ) (ne : γ t ≠ z) : γ (t + gap a.k (γ t) z) = z := by
  apply a.alpha (mem_range_self _) hz
  rw [h.param,mul_add,Circle.exp_add,a.gap_exp (mem_range_self _) hz ne,← h.param]
  exact mul_div_cancel _ _

namespace Test

def mark (j : Test) (a : Sectors γ) (x : Plane) :=
  (if j.sign = 1 then x.2 else x.1) +
    gap a.k (atPair γ j.X x) (atPair γ j.Z x)

namespace Track
variable (f : j.Track a p q δ r K) (h : Calibrated a)
include h f

theorem predicted {x : Plane} (hx : x ∈ K) :
    γ (j.mark a x) = atPair γ j.Z x := by
  have ne := h.ne (f.ordered hx).1 (f.ordered hx).2
  have eq : atPair γ j.X x = γ (if j.sign = 1 then x.2 else x.1) := by
    cases j <;> norm_num [atPair,X,sign]
  have zn := (j.shot (mem_range_self _) (mem_range_self _) ne).zx.symm
  unfold mark
  rw [eq]
  exact h.seek (f.actual _ hx) (eq ▸ (show atPair γ j.X x ≠ atPair γ j.Z x from zn))

theorem ordered_mark {x : Plane} (hx : x ∈ K) :
    j.mark a x ∈ Ioo x.2 (x.1+1) ∧ j.mark a x =
      if j.sign = 1 then x.1+1-j.span a x else x.2+j.span a x := by
  have ne := h.ne (f.ordered hx).1 (f.ordered hx).2
  have fw := h.forward (f.ordered hx).1 (f.ordered hx).2
  have rv := h.reverse (f.ordered hx).1 (f.ordered hx).2
  have t := j.shot (mem_range_self _) (mem_range_self _) ne
  have zz : gap a.k (atPair γ j.X x) (atPair γ j.Z x) ∈ Ioo 0 1 :=
    a.positive _ t.atX _ (f.actual _ hx) t.zx.symm
  obtain ⟨l,u⟩ := zz
  have s := (f.label x hx).2
  cases j <;> norm_num [mark,span,Sectors.separation,sign,atPair,X,Y,fw,rv,mem_Ioo] at l u s ⊢ <;>
    constructor
  all_goals first | constructor <;> linarith | linarith

theorem continuous_mark : ContinuousOn (j.mark a) K := by
  obtain ⟨cx,_,cz,_⟩ := j.continuous h.cont
  have t (x : Plane) (hx : x ∈ K) := j.shot (mem_range_self _) (mem_range_self _)
    (h.ne (f.ordered hx).1 (f.ordered hx).2)
  have xz : ContinuousOn (fun x => a.k.χ (atPair γ j.X x) (atPair γ j.Z x)) K :=
    a.k.cont.comp (cx.prodMk cz).continuousOn (fun x hx =>
      ⟨a.on_curve (t x hx).atX, f.actual x hx, (t x hx).zx.symm⟩)
  have zx : ContinuousOn (fun x => a.k.χ (atPair γ j.Z x) (atPair γ j.X x)) K :=
    a.k.cont.comp (cz.prodMk cx).continuousOn (fun x hx =>
      ⟨a.on_curve (f.actual x hx), (t x hx).atX, (t x hx).zx⟩)
  have ct : Continuous (fun x : Plane => if j.sign = 1 then x.2 else x.1) := by
    by_cases e : j.sign = 1
    · simp only [if_pos e]; exact continuous_snd
    simp only [if_neg e]
    exact continuous_fst
  exact ct.continuousOn.add ((xz.sub zx).add continuousOn_const)

/-- Even if the two projections come from different tips, every real
mark on the trimmed complementary interval occurs on this one set. -/
theorem sweep {l u : ℝ} (hp : p ∈ Icc l u ×ˢ Icc l u)
    (hq : q ∈ Icc l u ×ˢ Icc l u) :
    Icc (u+δ) (l+1-δ) ⊆ j.mark a '' K := by
  have inc : segment ℝ p q ⊆ Icc l u ×ˢ Icc l u :=
    ((convex_Icc l u).prod (convex_Icc l u)).segment_subset hp hq
  obtain ⟨x,⟨hx,hx'⟩,sx⟩ := f.high
  obtain ⟨y,⟨hy,hy'⟩,sy⟩ := f.low
  have ax := (f.ordered_mark h hx).2
  have ay := (f.ordered_mark h hy).2
  by_cases e : j.sign = 1
  · rw [if_pos e] at ax ay
    exact (Icc_subset_Icc (by linarith [(inc hx').1.2] : j.mark a x ≤ u+δ)
      (by linarith [(inc hy').1.1] : l+1-δ ≤ j.mark a y)).trans
      (f.connected.isPreconnected.intermediate_value hx hy (f.continuous_mark h))
  rw [if_neg e] at ax ay
  exact (Icc_subset_Icc (by linarith [(inc hy').2.2] : j.mark a y ≤ u+δ)
    (by linarith [(inc hx').2.1] : l+1-δ ≤ j.mark a x)).trans
    (f.connected.isPreconnected.intermediate_value hy hx (f.continuous_mark h))

theorem actual_sweep {l u : ℝ} (hp : p ∈ Icc l u ×ˢ Icc l u)
    (hq : q ∈ Icc l u ×ˢ Icc l u) :
    γ '' Icc (u+δ) (l+1-δ) ⊆ atPair γ j.Z '' K := by
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨x,hx,rfl⟩ := f.sweep h hp hq hw
  exact ⟨x,hx,(f.predicted h hx).symm⟩

end Track
end Test
end SquarePeg.SidePasting
