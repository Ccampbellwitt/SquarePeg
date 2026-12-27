import SquarePeg.NestedSweep

/-! # Connected angle tests at fixed outer radius near an isolated site -/

noncomputable section
namespace SquarePeg.RadiusSweep
open Set ChartBundle InvariantFour LongSweep PhysicalLevel PatchCompact LocalizedSweep
open scoped unitInterval

variable {γ : ℝ → ℂ} {t r R : ℝ} {D : ChartData γ}

def Isolated (γ : ℝ → ℂ) (t r : ℝ) : Prop :=
  ∀ x ∈ Icc (t-r) (t+r), x ≠ t → ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
    ∃ w : ℂ, StrictMonoOn (fun y => (w * γ y).re) U

def radius (z : ℂ) (q : Four) : ℝ :=
  max (max (dist q.1.1 z) (dist q.1.2 z)) (max (dist q.2.1 z) (dist q.2.2 z))

theorem continuous_radius (z : ℂ) : Continuous (radius z) := by
  unfold radius
  fun_prop

theorem upper (z : ℂ) (q : Four) : side q ≤ 2 * radius z q := by
  have h := dist_triangle_right q.1.2 q.1.1 z
  rw [dist_eq_norm] at h
  have e : max (dist q.1.1 z) (dist q.1.2 z) ≤ radius z q := le_max_left _ _
  unfold side
  linarith [le_max_left (dist q.1.1 z) (dist q.1.2 z),
    le_max_right (dist q.1.1 z) (dist q.1.2 z)]

theorem small (D : ChartData γ) (hr : r < 1/4) (hi : Isolated γ t r) (hR : 0 < R) :
    ∃ δ > (0:ℝ), ∀ q, ClosedPatch γ t r q → Allowed D q → side q < δ →
      radius (γ t) q < R := by
  let cover := {U : Set ℝ | IsOpen U ∧ ((∀ y ∈ U, dist (γ y) (γ t) < R) ∨
    ∃ w : ℂ, StrictMonoOn (fun y => (w * γ y).re) U)}
  have full : Icc (t-r) (t+r) ⊆ ⋃₀ cover := by
    intro x hx
    by_cases e : x = t
    · subst x
      exact mem_sUnion.mpr ⟨γ ⁻¹' Metric.ball (γ t) R,
        ⟨Metric.isOpen_ball.preimage D.cont,Or.inl (fun _ h => h)⟩,Metric.mem_ball_self hR⟩
    obtain ⟨U,o,a,w⟩ := hi x hx e
    exact mem_sUnion.mpr ⟨U,⟨o,Or.inr w⟩,a⟩
  obtain ⟨η,hη,sub⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_Icc
    (fun _ h => h.1) full
  obtain ⟨δ,hδ,far⟩ := ShortRectangles.gap_floor D
    (lt_min hη (show (0:ℝ) < 1/2 by norm_num)) (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  rintro _ ⟨a,b,d,c,l,u,i,j,k,_,rfl⟩ ⟨_,hp,_,hs⟩ h
  change γ b + γ c - γ a - γ d = 0 at hp
  change ‖γ d - γ b‖ ≤ ‖γ b - γ a‖ at hs
  change ‖γ b - γ a‖ < δ at h
  have ac : c-a < η := by
    by_contra! e
    have f := far a c ⟨(min_le_left _ _).trans e,by linarith [min_le_right η (1/2:ℝ)]⟩
    rw [show γ c - γ a = γ d - γ b by linear_combination hp] at f
    exact not_le.mpr h (f.trans hs)
  obtain ⟨U,⟨_,test⟩,inc⟩ := sub a ⟨l,by linarith⟩
  have mem (x : ℝ) (lo : a ≤ x) (up : x ≤ c) : x ∈ U := by
    apply inc
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith
  have A := mem a le_rfl (by linarith)
  have B := mem b i.le (by linarith)
  have E := mem d (by linarith) k.le
  have C := mem c (by linarith) le_rfl
  rcases test with near | ⟨w,mono⟩
  · exact max_lt (max_lt (near a A) (near b B)) (max_lt (near d E) (near c C))
  · have eq := congrArg (fun z : ℂ => (w * z).re) hp
    simp only [mul_sub,mul_add,mul_zero,Complex.sub_re,Complex.add_re,Complex.zero_re] at eq
    exfalso
    linarith [mono A B i,mono E C k]

theorem separator (h : Site D t) (hr : 0 < r) (hr' : r < 1/4) (hi : Isolated γ t r) :
    ∃ M > (0:ℝ), ∀ R ∈ Ioo (0:ℝ) M, ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, ClosedPatch γ t r q ∧ Allowed D q ∧ radius (γ t) q = R) ∧
      ∀ f : Four → I, Continuous f → ∃ q ∈ S, Shape D q (f q) := by
  obtain ⟨M,hM,all⟩ := h r hr
  refine ⟨M/2,half_pos hM,?_⟩
  rintro R ⟨hR,lt⟩
  obtain ⟨δ,hδ,lo⟩ := small D hr' hi hR
  let m := min δ M / 2
  have hm : 0 < m := half_pos (lt_min hδ hM)
  have md : m < δ := (half_lt_self (lt_min hδ hM)).trans_le (min_le_left _ _)
  have mm : m < M := (half_lt_self (lt_min hδ hM)).trans_le (min_le_right _ _)
  have ck : IsCompact (NestedSweep.band D t r m M) := PatchCompact.compact D hr' hm
  obtain ⟨S,ss,cs,con,z,fs⟩ := DemandLevels.cut D ck (fun _ hq => hq.2.1)
    (NestedSweep.force_band (all m ⟨hm,mm⟩) mm.le)
    ((continuous_radius (γ t)).sub (continuous_const (y := R))).continuousOn
    (fun q hq e => sub_nonpos.mpr (lo q hq.1 hq.2.1 (e.trans_lt md)).le)
    (fun q _ e => sub_nonneg.mpr (by linarith [upper (γ t) q]))
  exact ⟨S,cs,con,fun q hq => ⟨(ss hq).1,(ss hq).2.1,sub_eq_zero.mp (z q hq)⟩,fs⟩

end SquarePeg.RadiusSweep
end
