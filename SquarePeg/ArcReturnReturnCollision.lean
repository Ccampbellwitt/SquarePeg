import SquarePeg.ArcReturn

/-! Positive-scale collision of the two marks forces the fourth corner.
No winding inputs are needed. The compact set can be arbitrary. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

theorem separation_estimate {U V W L : ℂ} {q p : ℝ}
    (hw : W = U + (q:ℂ)*(fourth U V - U))
    (hl : L = V + (p:ℂ)*(fourth U V - V)) :
    ‖W - fourth U V‖ ≤ √2 * ‖W - L‖ := by
  let a := ((q:ℂ) - 1) + ((q:ℂ) - (p:ℂ))*Complex.I
  have h : ‖(q:ℂ) - 1‖ ≤ ‖a‖ := by
    have ha : a.re = q-1 := by simp [a]
    have r := Complex.abs_re_le_norm a
    rw [ha] at r
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact r
  have diag : W - fourth U V = Encounter.P * (((q:ℂ)-1)*(V-U)) := by
    rw [hw]; unfold fourth Encounter.P; ring
  have sep : W - L = a*(V-U) := by
    rw [hw,hl]; unfold fourth a; ring
  rw [diag,sep,norm_mul,Encounter.P_norm,norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (Real.sqrt_nonneg _)

theorem exact_corner {G : Set ℂ} {U V : ℂ} (u : U ∈ G) (v : V ∈ G) (n : V ≠ U)
    (y : third U V ∈ G) (w : fourth U V ∈ G) : Exchange.HasCenteredSquare G := by
  apply Exchange.square_of_centered_diagonals u v w y
  · exact sub_ne_zero.mpr (SidePasting.F_ne n.symm (F := fourth U V) rfl).1
  · unfold third fourth
    linear_combination -(V-U) * Complex.I_mul_I
  unfold third fourth
  ring

/-- Uniform separation across all contacts and all possible families. -/
theorem protected_separation {G : Set ℂ} (cg : IsCompact G)
    (miss : ¬ Exchange.HasCenteredSquare G) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U ∈ G, ∀ V ∈ G, r ≤ ‖V-U‖ → third U V ∈ G →
      ∀ W ∈ G, ∀ L : ℂ, ∀ q p : ℝ, W = U + (q:ℂ)*(fourth U V - U) →
        L = V + (p:ℂ)*(fourth U V - V) → δ ≤ ‖W-L‖ := by
  let K : Set (ℂ × ℂ × ℂ) := (G ×ˢ G ×ˢ G) ∩
    ({x | r ≤ ‖x.2.1 - x.1‖} ∩ {x | third x.1 x.2.1 ∈ G})
  have cU : Continuous (fun x : ℂ × ℂ × ℂ => x.1) := continuous_fst
  have cV : Continuous (fun x : ℂ × ℂ × ℂ => x.2.1) := continuous_fst.comp continuous_snd
  have cW : Continuous (fun x : ℂ × ℂ × ℂ => x.2.2) := continuous_snd.comp continuous_snd
  have cd := (continuous_const (y := Complex.I)).mul (cV.sub cU)
  have ck : IsCompact K := (cg.prod (cg.prod cg)).inter_right
    ((isClosed_le continuous_const (cV.sub cU).norm).inter (cg.isClosed.preimage (cU.add cd)))
  let f := fun x : ℂ × ℂ × ℂ => ‖x.2.2 - fourth x.1 x.2.1‖
  have cf : Continuous f := (cW.sub (cV.add cd)).norm
  by_cases ne : K.Nonempty
  · obtain ⟨x,hx,minim⟩ := ck.exists_isMinOn ne cf.continuousOn
    have pos : 0 < f x := by
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      intro eq
      have v : x.2.1 ≠ x.1 := sub_ne_zero.mp (norm_pos_iff.mp (hr.trans_le hx.2.1))
      exact miss (exact_corner hx.1.1 hx.1.2.1 v hx.2.2 (eq ▸ hx.1.2.2))
    have d : 0 < √2 := by positivity
    refine ⟨f x / √2,div_pos pos d,?_⟩
    intro U hu V hv len y W hw L q p a b
    rw [div_le_iff₀ d,mul_comm]
    exact (minim (show (U,V,W) ∈ K from ⟨⟨hu,hv,hw⟩,len,y⟩)).trans (separation_estimate a b)
  refine ⟨1,one_pos,?_⟩
  intro U hu V hv len y W hw
  exact (ne ⟨(U,V,W),⟨hu,hv,hw⟩,len,y⟩).elim

theorem square_of_close_returns {G : Set ℂ} (cg : IsCompact G)
    {r : ℝ} (hr : 0 < r)
    (close : ∀ ε : ℝ, 0 < ε → ∃ U ∈ G, ∃ V ∈ G, r ≤ ‖V-U‖ ∧ third U V ∈ G ∧
      ∃ W ∈ G, ∃ L : ℂ, ∃ q p : ℝ, W = U + (q:ℂ)*(fourth U V - U) ∧
        L = V + (p:ℂ)*(fourth U V - V) ∧ ‖W-L‖ < ε) :
    Exchange.HasCenteredSquare G := by
  by_contra miss
  obtain ⟨δ,pos,sep⟩ := protected_separation cg miss hr
  obtain ⟨U,hu,V,hv,len,y,W,hw,L,q,p,a,b,small⟩ := close δ pos
  exact (not_le_of_gt small) (sep U hu V hv len y W hw L q p a b)

end SquarePeg.ArcReturn
