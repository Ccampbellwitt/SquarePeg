import SquarePeg.ClipOrientation

/-! Uniform comparison signs without any rate for the approach
of the actual predictions to a tip. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal.Short
open Set Test Run

variable {γ : ℝ → ℂ} {a : Sectors γ} {b : ℝ} (s : Short a b) (h : Calibrated a)
    {p q : Plane} {x y : ℝ}

include s h

theorem narrow (δ : ℝ) (d : 0 < δ) :
    ∃ t > 0, ∀ z ∈ band t, r a z = 0 →
      (charge a z = 0 ∧ group a z = 0) ∨
      (charge a z = 1 ∧ group a z = 1 ∧ z.2 - origin a z < δ) ∨
      (charge a z = 0 ∧ group a z = 1 ∧ z.2 + Test.G.span a z - z.1 < δ) := by
  let ε := min (δ/2) (1/4)
  have e : 0 < ε := by unfold ε; positivity
  obtain ⟨l,pl,close⟩ := a.collar h.compact h.alpha_cont e
  obtain ⟨u,pu,small⟩ := h.small pl
  refine ⟨min b (min u ε),lt_min s.size (lt_min pu e),?_⟩
  intro z m v
  have mz : z ∈ band b := band_mono (min_le_left ..) m
  have uz : z ∈ band u := band_mono (min_le_left ..) (band_mono (min_le_right ..) m)
  have w : z.2 - z.1 < ε := (band_mono (min_le_right ..) (band_mono (min_le_right ..) m)).2
  obtain ⟨n,l⟩ := close (target h (s.strip mz)) v.le
    ((Test.G.distance _ _).trans_lt (small z uz))
  change |Test.G.level a z - n| < ε at l
  have b₁ : ε ≤ δ/2 := min_le_left ..
  have b₂ : ε ≤ 1/4 := min_le_right ..
  have f := s.key h mz v
  by_cases j : charge a z = 0
  · by_cases k : group a z = 0
    · exact Or.inl ⟨j,k⟩
    have r : complement a z ≠ 0 := by simp [complement,j,k]
    obtain ⟨i,t,e⟩ := s.late h mz v r
    have y : (n:ℝ) ≤ 0 := by
      by_contra! z'
      have j' : 0 < n := by exact_mod_cast z'
      have g : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
      linarith [(abs_lt.mp l).1]
    exact Or.inr (Or.inr ⟨j,if_pos ⟨i,t⟩,by linarith [(abs_lt.mp l).2]⟩)
  obtain ⟨i,t⟩ := s.selected h mz v j
  have y : (1:ℝ) ≤ n := by
    have yn : 0 < (n:ℝ) := by linarith [(abs_lt.mp l).2]
    have k : 0 < n := by exact_mod_cast yn
    exact_mod_cast (show (1:ℤ) ≤ n by omega)
  obtain ⟨c,q⟩ := s.unit_charge h mz v j
  exact Or.inr (Or.inl ⟨c,q,by unfold origin; linarith [(abs_lt.mp l).1]⟩)


theorem first_edges (l : Outside (r a) (band b) p x) (m : Outside (r a) (band b) q y) :
    Edges (r a) (charge a) (group a) (origin a) p q (band b) := by
  apply Edges.of_narrow (a.cr.comp (pred_cont h.cont)) l m
  intro δ d
  obtain ⟨t,pt,u⟩ := s.narrow h δ d
  refine ⟨t,pt,?_⟩
  intro z e f
  rcases u z e f with i|⟨i,j,w⟩|⟨i,j,w⟩
  · exact Or.inl i
  · exact Or.inr (Or.inl ⟨i.trans j.symm,by simp [j],w⟩)
  exact Or.inr (Or.inr ⟨i,by simp [j],by unfold origin; linarith [e.1]⟩)

theorem second_edges (l : Outside (r a) (band b) p x) (m : Outside (r a) (band b) q y) :
    Edges (r a ∘ rev) (complement a ∘ rev) ((-group a) ∘ rev)
      (opposite a) (rev p) (rev q) (band b) := by
  have f := l.mirror
  have w := m.mirror
  rw [rev_band] at f w
  apply Edges.of_narrow ((a.cr.comp (pred_cont h.cont)).comp continuous_rev) f w
  intro δ d
  obtain ⟨t,pt,u⟩ := s.narrow h δ d
  refine ⟨t,pt,?_⟩
  intro z e a₀
  rcases u _ (in_rev e) a₀ with ⟨i,j⟩|⟨i,j,v⟩|⟨i,j,v⟩
  · exact Or.inl (by simp [complement,i,j])
  · refine Or.inr (Or.inr ⟨by simp [complement,i,j],by simp [j],?_⟩)
    unfold origin at v
    unfold opposite
    simp only [rev_snd] at v ⊢
    linarith [e.1]
  refine Or.inr (Or.inl ⟨by simp [complement,i],by simp [j],?_⟩)
  unfold opposite
  simp only [rev_snd,rev_fst] at v ⊢
  linarith

end SquarePeg.SidePasting.Diagonal.Short
