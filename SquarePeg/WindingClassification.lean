import SquarePeg.AnchorTransport

/-!
# Classification of winding values of a Jordan parametrization

Two distinct nonzero winding values would supply two corrected bearings
of the same nonzero degree. Pasting them across one winding level would
extend that degree to the plane. The complementary arcs argument then
forces the unique nonzero value to be a unit.
-/

noncomputable section
namespace SquarePeg.WindingClassification
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  RhoAlphaConstruction AnchorTransport
open scoped unitInterval ComplexConjugate

variable {γ : ℝ → ℂ} (hc : Continuous γ) (hp : Function.Periodic γ 1)
  (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v) {O q : ℂ}

private theorem power_phase (m : ℤ) (t : ℝ) :
    Circle.exp (2 * π * t) ^ m = Circle.exp (2 * π * ((m : ℝ) * t)) := by
  rw [show 2 * π * ((m : ℝ) * t) = m • (2 * π * t) by rw [zsmul_eq_mul]; ring]
  exact (Circle.expHom.map_zsmul (2 * π * t) m).symm

include hc hp hi in
theorem open_level (m : ℤ) : IsOpen {x | x ∉ range γ ∧ winding γ x = m} := by
  have e : {x | x ∉ range γ ∧ winding γ x = m} =
      (range γ)ᶜ ∩ winding γ ⁻¹' Ioo ((m : ℝ) - 1) (m + 1) := by
    ext x
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,show winding γ x ∈ Ioo ((m : ℝ) - 1) (m + 1) from
        ⟨by linarith,by linarith⟩⟩
    · rintro ⟨hx,hl,hr⟩
      obtain ⟨n,hn⟩ := winding_int hc hp hx
      change (m : ℝ) - 1 < winding γ x at hl
      change winding γ x < (m : ℝ) + 1 at hr
      rw [hn] at hl hr
      have h₁ : m - 1 < n := by exact_mod_cast hl
      have h₂ : n < m + 1 := by exact_mod_cast hr
      exact ⟨hx, hn.trans (by rw [show n = m by omega])⟩
  rw [e]
  exact (continuousOn_winding_compl hc hp hi).isOpen_inter_preimage
    (RhoAlphaConstruction.isClosed_range hc hp hi).isOpen_compl isOpen_Ioo

include hc hp hi in
theorem nonzero_unique (hO : O ∉ range γ) (hq : q ∉ range γ)
    (ho : winding γ O ≠ 0) (hn : winding γ q ≠ 0) :
    winding γ q = winding γ O := by
  classical
  by_contra hne
  obtain ⟨m,hm⟩ := winding_int hc hp hO
  obtain ⟨n,hn'⟩ := winding_int hc hp hq
  have hm0 : m ≠ 0 := by intro e; exact ho (by rw [hm,e,Int.cast_zero])
  have hn0 : n ≠ 0 := by intro e; exact hn (by rw [hn',e,Int.cast_zero])
  obtain ⟨a,ca,ha⟩ := alphaOnComplement_of_winding hc hp hi hO hm
  obtain ⟨b,cb,hb⟩ := alphaOnComplement_of_winding hc hp hi hq hn'
  let S := {x | x ∉ range γ ∧ winding γ x = m}
  have op : IsOpen S := open_level hc hp hi m
  have inside : O ∈ S := ⟨hO,hm⟩
  have cl {x : ℂ} (hx : x ∈ closure S) (hx' : x ∉ range γ) :
      winding γ x = m := by
    have c := (continuousOn_winding_compl hc hp hi x hx').mono
      (show S ⊆ (range γ)ᶜ from fun _ h => h.1)
    have h : winding γ x ∈ closure ({(m : ℝ)} : Set ℝ) :=
      c.mem_closure hx (fun _ h => h.2)
    rwa [isClosed_singleton.closure_eq, mem_singleton_iff] at h
  have ea (t : ℝ) : a (γ t) ^ n = Circle.exp (2 * π * ((↑(m * n) : ℝ) * t)) := by
    rw [ha,power_phase,Int.cast_mul]
    congr 1
    ring
  have eb (t : ℝ) : b (γ t) ^ m = Circle.exp (2 * π * ((↑(m * n) : ℝ) * t)) := by
    rw [hb,power_phase,Int.cast_mul]
    congr 1
    ring
  apply not_exists_alpha_degree hc hp hi (mul_ne_zero hm0 hn0)
  refine ⟨S.piecewise (fun z => b z ^ m) (fun z => a z ^ n), continuous_piecewise ?_
    ((cb.zpow m).mono ?_) ((ca.zpow n).mono ?_), ?_⟩
  · intro x hx
    rw [op.frontier_eq] at hx
    have hz : x ∈ range γ := by
      by_contra h
      exact hx.2 ⟨h,cl hx.1 h⟩
    obtain ⟨t,rfl⟩ := hz
    exact (eb t).trans (ea t).symm
  · rintro x hx (e : x = q)
    exact hne ((cl (e ▸ hx) hq).trans hm.symm)
  · rw [op.isClosed_compl.closure_eq]
    rintro x hx (e : x = O)
    exact hx (e.symm ▸ inside)
  · intro t
    simp only [Set.piecewise, eb, ea, ite_self]

include hc hp hi in
theorem winding_sign (hO : O ∉ range γ) (ho : winding γ O ≠ 0) :
    winding γ O = 1 ∨ winding γ O = -1 := by
  obtain ⟨m,hm⟩ := winding_int hc hp hO
  have hm0 : m ≠ 0 := by intro e; exact ho (by rw [hm,e,Int.cast_zero])
  have hw : ∀ W ∉ range γ, ∃ n : ℤ, winding γ W = (m : ℝ) * n := by
    intro W hW
    by_cases h : winding γ W = 0
    · exact ⟨0,by simp [h]⟩
    · exact ⟨1,by rw [nonzero_unique hc hp hi hO hW ho h,hm,Int.cast_one,mul_one]⟩
  rcases winding_common_divisor hc hp hi hm0 hw with e | e
  · left; simp [hm,e]
  · right; simp [hm,e]

include hc hp hi in
/-- The sign is the only orientation choice. No winding or separation
hypothesis is imposed on the input curve. -/
theorem exists_orientation :
    ∃ O ∉ range γ, (winding γ O = 1 ∨ winding γ O = -1) ∧
      ∀ W ∉ range γ, winding γ W = 0 ∨ winding γ W = winding γ O := by
  obtain ⟨O,hO,ho⟩ := exists_nonzero_winding hc hp hi
  refine ⟨O,hO,winding_sign hc hp hi hO ho,fun W hW => ?_⟩
  exact or_iff_not_imp_left.mpr (nonzero_unique hc hp hi hO hW ho)

include hc hp hi in
theorem dichotomy (hO : O ∉ range γ) (hw : winding γ O = 1) :
    WindingDichotomy γ := by
  intro W hW
  refine or_iff_not_imp_left.mpr (fun h => ?_)
  exact (nonzero_unique hc hp hi hO hW (by simp [hw]) h).trans hw

include hc in
theorem winding_conj (hO : O ∉ range γ) :
    winding (fun t => conj (γ t)) (conj O) = - winding γ O := by
  have clear : Clear (fun s : I => γ s - O) :=
    ⟨(hc.comp continuous_subtype_val).sub continuous_const,
      fun s => sub_ne_zero.mpr (fun h => hO ⟨s,h⟩)⟩
  unfold winding
  rw [← neg_div, ← clear.star]
  simp only [map_sub]

end SquarePeg.WindingClassification
end
