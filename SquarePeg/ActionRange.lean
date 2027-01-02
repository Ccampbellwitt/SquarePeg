import SquarePeg.ActionCritical

/-!
# A two-sided bound for an angular jump

Use one degree that vanishes at the starting angle and survives at
the final angle. Test changes in the middle at any intermediate
level between the two reverse costs. We may follow both tests down
to a separate, smaller positive level.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set
universe u v

variable {I : Type v} {F : Sweep.{u} I}

structure Ends (F : Sweep I) where
  first : I
  last : I
  period : ℝ
  pos : 0 < period
  zero : ∀ t ∈ Ioo 0 period, Subsingleton ((F.sys first).atLevel t)
  full : ∀ t ∈ Ioo 0 period, ∀ s ∈ Ioo 0 period, ∀ h : t ≤ s,
    ∃ x y : (F.sys last).atLevel s,
      (F.sys last).down h x ≠ (F.sys last).down h y

namespace Ends
variable (E : Ends F) (i : I) {s t b a : ℝ}

theorem reaches_low (h : t ≤ b) (ht : t ∈ Ioo 0 E.period)
    (hs : s ∈ Ioo 0 E.period) (ts : t ≤ s)
    (up : F.cost i E.last ≤ 0) (back : b + F.cost E.last i ≤ s) :
    ∃ x y : (F.sys i).atLevel b, (F.sys i).down h x ≠ (F.sys i).down h y := by
  obtain ⟨x,y,d⟩ := E.full t ht s hs ts
  have p : t + F.cost i i ≤ b := by simpa [F.diag] using h
  have q : t + F.cost i E.last ≤ t := by linarith
  have r : t + F.cost i E.last ≤ b := by linarith
  have w : t + F.cost E.last E.last ≤ s := by simpa [F.diag] using ts
  refine ⟨F.move back x,F.move back y,?_⟩
  intro f
  rw [← F.same p h,← F.same p h] at f
  have g := congrArg (F.move q) f
  rw [F.chain p q r,F.chain p q r,F.chain back r w,F.chain back r w,
      F.same w ts,F.same w ts] at g
  exact d g

theorem lost (ht : t ∈ Ioo 0 E.period)
    (up : F.cost E.first i ≤ 0) (back : t + F.cost i E.first ≤ a)
    (ta : t ≤ a) (x y : (F.sys i).atLevel a) :
    (F.sys i).down ta x = (F.sys i).down ta y := by
  have u : t + F.cost E.first i ≤ t := by linarith
  have w : t + F.cost i i ≤ a := by simpa [F.diag] using ta
  have g := congrArg (F.move u) ((E.zero t ht).elim (F.move back x) (F.move back y))
  rw [F.chain back u w,F.chain back u w,F.same w ta,F.same w ta] at g
  exact g

theorem two_costs (hn : 0 < b) (bp : b < E.period) (ba : b ≤ a)
    (u : F.cost E.first i ≤ 0) (v : F.cost i E.last ≤ 0)
    (l : F.cost i E.first < a) (r : b + F.cost E.last i < E.period) :
    ¬ Function.Surjective ((F.sys i).down ba) := by
  let s := max b (b + F.cost E.last i)
  let t := min b (a - F.cost i E.first)
  have tb : t ≤ b := min_le_left _ _
  have bs : b ≤ s := le_max_left _ _
  have ht : t ∈ Ioo 0 E.period :=
    ⟨lt_min hn (sub_pos.mpr l),tb.trans_lt bp⟩
  have hs : s ∈ Ioo 0 E.period := ⟨hn.trans_le bs,max_lt bp r⟩
  obtain ⟨x,y,d⟩ := E.reaches_low i tb ht hs (tb.trans bs) v (le_max_right _ _)
  rintro surj
  obtain ⟨x',rfl⟩ := surj x
  obtain ⟨y',rfl⟩ := surj y
  rw [Tower.comp,Tower.comp] at d
  exact d (E.lost i ht u (le_sub_iff_add_le.mp (min_le_right _ _)) (tb.trans ba) x' y')

theorem period_le (refl : ∀ t, ∀ h : t ≤ t,
    Function.Surjective ((F.sys i).down h))
    (u : F.cost E.first i ≤ 0) (v : F.cost i E.last ≤ 0)
    (l : 0 ≤ F.cost i E.first) (r : 0 ≤ F.cost E.last i) :
    E.period ≤ F.cost i E.first + F.cost E.last i := by
  by_contra! h
  let b := (F.cost i E.first + E.period - F.cost E.last i)/2
  exact E.two_costs i (b := b) (by unfold b; linarith) (by unfold b; linarith) le_rfl
    u v (by unfold b; linarith) (by unfold b; linarith) (refl b le_rfl)

end Ends
end SquarePeg.PegScale
