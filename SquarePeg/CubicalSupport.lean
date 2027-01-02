import SquarePeg.CubicalIndex

/-! # Locality, additivity and continuation of the mod-two index -/

noncomputable section
namespace SquarePeg.Cubical
open Filter Set CrossingMask
open scoped unitInterval Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Domain ι → ι → ℝ} {W V : Domain ι → Bit}

/-- Subtraction is addition in the coefficient field. -/
theorem index_sub (F : Domain ι → ι → ℝ) (W V : Domain ι → Bit) (n : ℕ) :
    index F (fun x => W x - V x) n = index F W n - index F V n := by
  simp only [index,sub_mul,box_sub]

theorem index_add (F : Domain ι → ι → ℝ) (W V : Domain ι → Bit) (n : ℕ) :
    index F (fun x => W x + V x) n = index F W n + index F V n := by
  simpa only [sub_eq_add_neg,ZMod.neg_eq_self_mod_two] using index_sub F W V n

/-- A weight vanishing near every root has zero index eventually.
No boundary condition is required here. -/
theorem index_empty (hc : Continuous F) (h : ∀ z, F z = 0 → ∀ᶠ y in 𝓝 z, W y = 0) :
    ∀ᶠ n : ℕ in atTop, index F W n = 0 := by
  let M (p : I × Domain ι) : Bit := if p.1 = 0 then W p.2 else 0
  have hv (p : I × Domain ι) (hp : F p.2 = 0) : ∀ᶠ y in 𝓝 p, M y = 0 := by
    filter_upwards [(continuous_snd.tendsto p).eventually (h _ hp)] with y hy
    simp [M,hy]
  have hw (p : I × Domain ι) (hp : F p.2 = 0) : ∀ᶠ y in 𝓝 p, M y = M p := by
    rw [(hv p hp).self_of_nhds]
    exact hv p hp
  have hi (p : I × Domain ι) (hp : F p.2 = 0) (hn : M p ≠ 0) : Interior p.2 :=
    (hn (hv p hp).self_of_nhds).elim
  filter_upwards [index_homotopy (H := fun p => F p.2) (hc.comp continuous_snd) hw hi]
    with n hn
  simpa [M] using hn

/-- Two masks which agree locally near the roots give the same charge. -/
theorem index_local (hc : Continuous F) (h : ∀ z, F z = 0 → ∀ᶠ y in 𝓝 z, W y = V y) :
    ∀ᶠ n : ℕ in atTop, index F W n = index F V n := by
  have he (z) (hz : F z = 0) : ∀ᶠ y in 𝓝 z, W y - V y = 0 :=
    (h z hz).mono (fun _ e => sub_eq_zero.mpr e)
  filter_upwards [index_empty hc (W := fun y => W y - V y) he] with n hn
  rw [index_sub] at hn
  exact sub_eq_zero.mp hn

/-- Agreement only at the actual zeros suffices for locally constant masks. -/
theorem index_eq (hc : Continuous F)
    (hw : ∀ z, F z = 0 → ∀ᶠ y in 𝓝 z, W y = W z)
    (hv : ∀ z, F z = 0 → ∀ᶠ y in 𝓝 z, V y = V z)
    (he : ∀ z, F z = 0 → W z = V z) :
    ∀ᶠ n : ℕ in atTop, index F W n = index F V n := by
  apply index_local hc
  intro z hz
  filter_upwards [hw z hz,hv z hz] with y hy hy'
  exact hy.trans ((he z hz).trans hy'.symm)

variable {H : I × Domain ι → ι → ℝ} {M : I × Domain ι → Bit}

omit [DecidableEq ι] [Fintype ι] in
theorem selected_compact (hc : Continuous H)
    (hw : ∀ z, H z = 0 → ∀ᶠ y in 𝓝 z, M y = M z) :
    IsCompact {p | H p = 0 ∧ M p ≠ 0} := by
  apply IsClosed.isCompact
  refine isClosed_iff_frequently.mpr ?_
  intro z hz
  have he : H z = 0 := isClosed_iff_frequently.mp (isClosed_eq hc continuous_const) z
    (hz.mono (fun _ h => h.1))
  obtain ⟨y,⟨_,hy⟩,hy'⟩ := (hz.and_eventually (hw z he)).exists
  exact ⟨he,hy' ▸ hy⟩

/-- If the selected initial charge is nonzero on arbitrarily fine
meshes, one connected set of selected roots crosses every time. -/
theorem index_crossing (hc : Continuous H)
    (hw : ∀ z, H z = 0 → ∀ᶠ y in 𝓝 z, M y = M z)
    (hi : ∀ z, H z = 0 → M z ≠ 0 → Interior z.2)
    (hn : ∃ᶠ n : ℕ in atTop, index (fun x => H (0,x)) (fun x => M (0,x)) n ≠ 0) :
    Crosses {p | H p = 0 ∧ M p ≠ 0} := by
  by_contra h
  obtain ⟨g,hg,h₀,h₁,hz,-⟩ := mask (Z := {z | H z = 0 ∧ M z ≠ 0}) (selected_compact hc hw) h
  let P (z : I × Domain ι) : Bit := if g z < 1/2 then M z else 0
  have hp (z) (he : H z = 0) : ∀ᶠ y in 𝓝 z, P y = P z := by
    by_cases hs : M z = 0
    · filter_upwards [hw z he] with y hy
      simp [P,hy,hs]
    rcases hz z ⟨he,hs⟩ with hv|hv
    · have hv' : g z < 1/2 := by rw [hv]; norm_num
      filter_upwards [hw z he,(hg.tendsto z).eventually (eventually_lt_nhds hv')] with y hy hgy
      simp only [P,hgy,hv',hy,if_true]
    · have hv' : 1/2 < g z := by rw [hv]; norm_num
      filter_upwards [(hg.tendsto z).eventually (eventually_gt_nhds hv')] with y hgy
      simp only [P,not_lt.mpr hgy.le,not_lt.mpr hv'.le,if_false]
  have hs (z) (he : H z = 0) (hP : P z ≠ 0) : Interior z.2 := by
    apply hi z he
    intro hM
    exact hP (by simp [P,hM])
  obtain ⟨n,hne,he⟩ := (hn.and_eventually (index_homotopy (M := P) hc hp hs)).exists
  have he₀ : (fun x => P (0,x)) = (fun x => M (0,x)) := by
    funext x
    exact if_pos (by rw [h₀]; norm_num : g (0,x) < 1/2)
  have he₁ : (fun x => P (1,x)) = (fun _ => 0) := by
    funext x
    exact if_neg (by rw [h₁]; norm_num : ¬ g (1,x) < 1/2)
  rw [he₀,he₁,index_zero] at he
  exact hne he

end SquarePeg.Cubical
