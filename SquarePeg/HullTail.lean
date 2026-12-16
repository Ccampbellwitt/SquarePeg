import SquarePeg.SupportRay
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Support maxima of a directed arc

Assume every point before a cut lies strictly behind a later point
in each tested projection. Then the final part of the arc has the
same support function as the whole arc. A reversed statement holds
after a cut. No regularity of the arc beyond continuity is used.
-/

noncomputable section
namespace SquarePeg.Hull
open Set

def proj (n z : ℂ) := n.re*z.re + n.im*z.im

def Behind (γ : ℝ → ℂ) (s : Set ℝ) (z : ℂ) : Prop :=
  ∀ n : ℂ, n ≠ 0 → ∃ t ∈ s, proj n z < proj n (γ t)

variable {m A M : ℝ} {h : ℝ → ℝ} {γ : ℝ → ℂ}

theorem proj_cont (n : ℂ) (c : Continuous γ) : Continuous (fun t => proj n (γ t)) := by
  unfold proj
  fun_prop

theorem Behind.mono {z : ℂ} {s t : Set ℝ} (b : Behind γ s z) (e : s ⊆ t) :
    Behind γ t z := by
  intro n hn
  obtain ⟨r,hr,f⟩ := b n hn
  exact ⟨r,e hr,f⟩

theorem tail_max (ch : Continuous h) (le : m ≤ A) (re : A ≤ M)
    (later : ∀ x ∈ Ioo m A, ∃ u ∈ Icc x M, h x < h u) :
    ∃ y ∈ Icc A M, ∀ x ∈ Icc m M, h x ≤ h y := by
  obtain ⟨y,hy,b⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr re) ch.continuousOn
  refine ⟨y,hy,?_⟩
  rcases (le.trans re).eq_or_lt with e|e
  · intro x hx
    exact b (show x ∈ Icc A M from ⟨by linarith [hx.1],hx.2⟩)
  have inc : Ioc m M ⊆ {x | h x ≤ h y} := by
    intro x hx
    obtain ⟨z,hz,f⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx.2) ch.continuousOn
    have hzy : A ≤ z := by
      apply le_of_not_gt
      intro bad
      obtain ⟨u,hu,lt⟩ := later z ⟨hx.1.trans_le hz.1,bad⟩
      exact not_le_of_gt lt (f (show u ∈ Icc x M from ⟨hz.1.trans hu.1,hu.2⟩))
    exact le_trans (show h x ≤ h z from f (show x ∈ Icc x M from ⟨le_rfl,hx.2⟩))
      (show h z ≤ h y from b ⟨hzy,hz.2⟩)
  have out := closure_minimal inc (isClosed_le ch continuous_const)
  rw [closure_Ioc e.ne] at out
  exact fun _ hx => out hx

theorem head_max (ch : Continuous h) (le : m ≤ A) (re : A ≤ M)
    (earlier : ∀ x ∈ Ioo A M, ∃ u ∈ Icc m x, h x < h u) :
    ∃ y ∈ Icc m A, ∀ x ∈ Icc m M, h x ≤ h y := by
  obtain ⟨y,hy,b⟩ := tail_max (h := fun x => h (-x)) (ch.comp continuous_neg)
    (neg_le_neg re) (neg_le_neg le) (by
      rintro x ⟨x₀,x₁⟩
      obtain ⟨u,⟨a,b⟩,hu⟩ := earlier (-x) ⟨by linarith,by linarith⟩
      exact ⟨-u,⟨by linarith,by linarith⟩,by simpa only [neg_neg] using hu⟩)
  refine ⟨-y,⟨by linarith [hy.2],by linarith [hy.1]⟩,?_⟩
  rintro x ⟨x₀,x₁⟩
  simpa only [neg_neg] using b (-x) ⟨neg_le_neg x₁,neg_le_neg x₀⟩

/-- If the probe starts behind the arc, so does every interior
point on the segment to a genuine mark of that arc. -/
theorem Behind.segment {s : Set ℝ} {p : ℂ} {t : ℝ} (hp : Behind γ s p) (ht : t ∈ s)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    Behind γ s (p + (r:ℂ)*(γ t - p)) := by
  intro n hn
  obtain ⟨u,hu,e⟩ := hp n hn
  have eq : proj n (p+(r:ℂ)*(γ t-p)) =
      proj n p + r * (proj n (γ t) - proj n p) := by
    simp [proj,Complex.mul_re,Complex.mul_im]
    ring
  rw [eq]
  rcases le_total (proj n (γ t)) (proj n p) with h | h
  · exact ⟨u,hu,lt_of_le_of_lt (by nlinarith [hr.1]) e⟩
  rcases h.eq_or_lt with h|h
  · exact ⟨u,hu,by simpa [← h] using e⟩
  exact ⟨t,ht,by nlinarith [hr.2]⟩

end SquarePeg.Hull
