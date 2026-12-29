import SquarePeg.HorizontalBases

/-! Move towards the highest point. A horizontal chord extending far
enough to the right of a recessed mark is the only competing exit. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

/-- Truncate only the real part of the probe. -/
theorem cut_hit (F : Box → ℂ) (g : Box → ℝ) (cf : Continuous F) (cg : Continuous g)
    (jump : Changes (fun u => bearing (F (u,0))) 0 1)
    (start : ∀ u, (F (u,0)).re ≤ g (u,0))
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, (F (u,v)).im < 0)
    (top : ∀ u, 0 < g (u,1) → (F (u,1)).re < 0)
    (wall : ∀ p, g p = 0 → (F p).im ≠ 0) :
    ∃ p, F p = 0 ∧ 0 < g p := by
  let H := fun p => clipped (F p) (g p) 0
  have ch : Continuous H := by
    have c := (Complex.continuous_re.comp cf).min cg
    have b := Complex.continuous_im.comp cf
    refine ((Complex.continuous_ofReal.comp c).add
      ((Complex.continuous_ofReal.comp b).mul (continuous_const (y := Complex.I)))).congr ?_
    intro p
    apply Complex.ext <;> simp [H,clipped]
  have ini : (fun u => bearing (H (u,0))) = (fun u => bearing (F (u,0))) := by
    funext u
    congr 1
    apply Complex.ext <;> simp [H,clipped,min_eq_left (start u)]
  have im (p) : (H p).im = (F p).im := by simp [H,clipped]
  have fin (u : I) : Safe (H (u,1)) := by
    rcases lt_trichotomy (g (u,1)) 0 with h|h|h
    · exact .inl ((min_le_right _ _).trans_lt h)
    · exact .inr ((im _).symm ▸ wall _ h)
    · exact .inl ((min_le_left _ _).trans_lt (top u h))
  obtain ⟨u,v,e⟩ := hit H ch (ini.symm ▸ jump)
    (fun u hu v => Or.inr (by rw [im]; exact (ends u hu v).ne)) fin
  have r : min (F (u,v)).re (g (u,v)) = 0 := congrArg Complex.re e
  have i : (F (u,v)).im = 0 := (im _).symm.trans (congrArg Complex.im e)
  have pos : 0 < g (u,v) :=
    lt_of_le_of_ne (r ▸ min_le_right (F (u,v)).re (g (u,v))) (fun h => wall _ h.symm i)
  refine ⟨(u,v),Complex.ext ?_ i,pos⟩
  rcases le_total (F (u,v)).re (g (u,v)) with h|h
  · rwa [min_eq_left h] at r
  · rw [min_eq_right h] at r
    exact (pos.ne' r).elim

def ShortRight (G : Set ℂ) (U : I → ℂ) (δ : ℝ) : Prop :=
  ∀ u z, z ∈ G → z.im = (U u).im → z.re - (U u).re < δ

/-- Only the initial anchor must lie strictly left of the recessed arc.
The motion may pass to the right of its deepest points. -/
theorem upper_square {G : Set ℂ} {ρ : ℂ → ℝ} {U B : I → ℂ} {δ D : ℝ}
    (cr : Continuous ρ) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (right : ∀ z : ℂ, D < z.re → ρ z < 0)
    (high : ∀ z : ℂ, (B 1).im < z.im → ρ z < 0)
    (cu : Continuous U) (cb : Continuous B)
    (hu : ∀ u, U u ∈ G) (hb : ∀ v, B v ∈ G)
    (start : Changes (fun u => bearing (probe ρ (B 0) (U u))) 0 1)
    (ends : ∀ u : I, u = 0 ∨ u = 1 → (U u).re = D)
    (left : ∀ u, (B 0).re < (U u).re)
    (pos : 0 < δ) (above : ∀ u v, δ ≤ (B v).im - (U u).im)
    (short : ShortRight G U δ) :
    Located G B U δ ∧ HasCenteredSquare G := by
  let F := readings ρ B U
  let x := fun p : Box => (U p.1).re - (B p.2).re
  have cf : Continuous F := by unfold F readings probe; fun_prop
  have cx : Continuous x := by unfold x; fun_prop
  have xp (u : I) : 0 < x (u,0) := sub_pos.mpr (left u)
  let w := fun u : I => (|(F (u,0)).re| + 1) / x (u,0)
  have cw : Continuous w := by
    have c : Continuous (fun u : I => (u,(0:I))) := continuous_id.prodMk continuous_const
    exact (((Complex.continuous_re.comp cf).comp c).abs.add continuous_const).div
      (cx.comp c) (fun u => (xp u).ne')
  have pw (u : I) : 0 < w u := div_pos (by positivity) (xp u)
  let g := fun p : Box => w p.1 * x p
  have cg : Continuous g := (cw.comp continuous_fst).mul cx
  have ini (u : I) : (F (u,0)).re ≤ g (u,0) := by
    dsimp only [g,w]
    rw [div_mul_cancel₀ _ (xp u).ne']
    linarith [le_abs_self (F (u,0)).re]
  have side (u : I) (e : u = 0 ∨ u = 1) (v : I) : (F (u,v)).im < 0 := by
    unfold F readings
    rw [(probe_coords _ _ _).2]
    apply right
    simp [second]
    linarith [ends u e, above u v]
  have cap (u : I) (h : 0 < g (u,1)) : (F (u,1)).re < 0 := by
    have h' := pos_of_mul_pos_right h (pw u).le
    unfold F readings
    rw [(probe_coords _ _ _).1]
    apply high
    simp [first]
    exact sub_pos.mp h'
  have wall (p : Box) (e : g p = 0) : (F p).im ≠ 0 := by
    have a := (mul_eq_zero.mp e).resolve_left (pw p.1).ne'
    have b := sub_eq_zero.mp a
    unfold F readings
    rw [(probe_coords _ _ _).2]
    intro h
    have c := short p.1 _ ((zero _).mp h) (by simp [second,b])
    simp [second] at c
    linarith [above p.1 p.2]
  obtain ⟨⟨u,v⟩,e,_⟩ := cut_hit F g cf cg start ini side cap wall
  change probe ρ (B v) (U u) = 0 at e
  obtain ⟨p,q⟩ := probe_coords ρ (B v) (U u)
  rw [e,Complex.zero_re] at p
  rw [e,Complex.zero_im] at q
  have a := Complex.abs_im_le_norm (U u - B v)
  rw [Complex.sub_im] at a
  have bound : δ ≤ ‖U u - B v‖ := by
    refine (above u v).trans (le_trans ?_ a)
    rw [← neg_sub]
    exact neg_le_abs _
  have loc : Located G B U δ :=
    ⟨u,v,hb v,hu u,(zero _).mp p.symm,(zero _).mp q.symm,bound⟩
  exact ⟨loc,loc.square pos⟩

end SquarePeg.GapDeformation
