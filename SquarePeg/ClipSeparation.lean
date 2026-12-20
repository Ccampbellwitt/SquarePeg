import SquarePeg.ClipLevels

/-! A positive lower bound for the chord when both cyclic gaps
are bounded below. No restriction on radial returns. -/
noncomputable section
namespace SquarePeg.Run
open Set SidePasting Real

variable {γ : ℝ → ℂ}

theorem lap_bound (c : Continuous γ) (per : Function.Periodic γ 1)
    (ne : ∀ z ∈ band 1, γ z.1 ≠ γ z.2)
    {δ : ℝ} (d : 0 < δ) :
    ∃ l > 0, ∀ x y : ℝ, δ ≤ y - x → δ ≤ x+1-y → l ≤ dist (γ x) (γ y) := by
  let U := Icc (0:ℝ) 1 ×ˢ Icc δ (1-δ)
  by_cases a : U.Nonempty
  · let f := fun z : Plane => dist (γ z.1) (γ (z.1+z.2))
    have cf : Continuous f := (c.comp continuous_fst).dist
      (c.comp (continuous_fst.add continuous_snd))
    obtain ⟨z,m,t⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn a cf.continuousOn
    obtain ⟨r,s⟩ := m.2
    have p : 0 < f z := dist_pos.mpr (ne (z.1,z.1+z.2)
      (by simp only [band,mem_setOf_eq]; constructor <;> linarith))
    refine ⟨_,p,?_⟩
    intro x y k q
    let n := ⌊x⌋
    have i : (x-(n:ℝ),y-x) ∈ U :=
      ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,k,by dsimp; linarith⟩
    have l := t i
    change _ ≤ dist (γ (x-n)) (γ (x-n+(y-x))) at l
    rw [show x-n+(y-x) = y-n by ring] at l
    simpa only [show γ (x-n) = γ x by simpa using per.sub_zsmul_eq (x := x) n,
      show γ (y-n) = γ y by simpa using per.sub_zsmul_eq (x := y) n] using l
  exact ⟨1,one_pos,fun x y k q =>
    (a ⟨(0,y-x),⟨le_rfl,zero_le_one⟩,k,by dsimp; linarith⟩).elim⟩

theorem Scan.excursions {ρ : ℂ → ℝ} {F : Plane → ℂ} {g : Plane → ℝ} {k : Plane → ℤ}
    (h : Scan γ ρ F g k) {ε : ℝ} (e : 0 < ε) :
    ∃ L > 0, ∀ x y u v : ℝ, u ∈ Ioo x y → v ∈ Ioo y (x+1) →
      ε ≤ dist (γ u) (γ y) → ε ≤ dist (γ v) (γ x) → L ≤ dist (γ x) (γ y) := by
  obtain ⟨δ,d,s⟩ := h.small ε e
  obtain ⟨L,l,b⟩ := lap_bound h.curve h.per h.apart d
  refine ⟨L,l,?_⟩
  intro x y u v a t r f
  apply b
  · by_contra! w
    exact not_le.mpr (s (u,y) ⟨sub_pos.mpr a.2,(sub_le_sub_left a.1.le y).trans_lt w⟩) r
  by_contra! w
  have m := s (v,x+1) ⟨sub_pos.mpr t.2,(sub_le_sub_left t.1.le _).trans_lt w⟩
  change dist (γ v) (γ (x+1)) < ε at m
  rw [h.per] at m
  exact not_lt.mpr f m

end SquarePeg.Run
