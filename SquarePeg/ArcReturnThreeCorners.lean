import SquarePeg.ArcReturnAnchorCover

/-! Three geometric obstructions to the positive level force a square.
The application to a Jordan curve uses the winding inputs on paper. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

/-- A quadrant containing the curve, with no equal contacts on its
two bounding rays that would put the diagonal corner in the interior.
Multiplication by e rotates and rescales the local coordinate frame. -/
def GapCorner (γ : Circle → ℂ) (ρ : ℂ → ℝ) (Z : ℂ) : Prop :=
  ∃ e : ℂ, e ≠ 0 ∧
    (∀ X ∈ range γ, 0 ≤ (e*(X-Z)).re ∧ 0 ≤ (e*(X-Z)).im) ∧
    (∀ X, 0 < ρ X → 0 < (e*(X-Z)).re ∧ 0 < (e*(X-Z)).im) ∧
    ∀ t : ℝ, 0 < t → ∀ B ∈ range γ, ∀ C ∈ range γ, ∀ D : ℂ,
      e*(B-Z) = (t:ℂ) → e*(C-Z) = Complex.I*(t:ℂ) →
      e*(D-Z) = (1+Complex.I)*(t:ℂ) → ρ D ≤ 0

theorem corner_at_start {U V : ℂ} (g : GapCorner γ ρ U) (hv : V ∈ range γ)
    (ne : V ≠ U) (y : third U V ∈ range γ) (q : 0 < ρ (fourth U V)) : False := by
  obtain ⟨e,en,cone,_,gap⟩ := g
  have b := cone V hv
  have a := (cone _ y).1
  have j : e*(third U V-U) = Complex.I*(e*(V-U)) := by unfold third; ring
  rw [j,Complex.I_mul_re] at a
  have im : (e*(V-U)).im = 0 := le_antisymm (neg_nonneg.mp a) b.2
  let t := (e*(V-U)).re
  have z : e*(V-U) = (t:ℂ) := by
    apply Complex.ext
    · rfl
    simpa only [Complex.ofReal_im] using im
  have tp : 0 < t := lt_of_le_of_ne b.1 (by
    intro h
    have t0 : t = 0 := h.symm
    rw [t0,Complex.ofReal_zero] at z
    exact (mul_ne_zero en (sub_ne_zero.mpr ne)) z)
  rw [z] at j
  refine (not_lt_of_ge (gap t tp V hv _ y _ z j ?_)) q
  rw [← z]
  unfold fourth
  ring

theorem corner_at_finish {U V : ℂ} (g : GapCorner γ ρ V) (hu : U ∈ range γ)
    (q : 0 < ρ (fourth U V)) : False := by
  obtain ⟨e,_,cone,inside,_⟩ := g
  have a := (inside _ q).2
  have j : e*(fourth U V-V) = -(Complex.I*(e*(U-V))) := by unfold fourth; ring
  rw [j,Complex.neg_im,Complex.I_mul_im] at a
  exact (not_lt_of_ge (cone _ hu).1) (neg_pos.mp a)

def Obstructs (γ : Circle → ℂ) (ρ : ℂ → ℝ) (Z : ℂ) :=
  ∀ U ∈ range γ, ∀ V ∈ range γ, V ≠ U → third U V ∈ range γ →
    0 < ρ (fourth U V) → Z ≠ U ∧ Z ≠ V

theorem corner_obstructs {Z : ℂ} (g : GapCorner γ ρ Z) : Obstructs γ ρ Z := by
  intro U hu V hv ne y q
  constructor
  · rintro rfl
    exact corner_at_start g hv ne y q
  rintro rfl
  exact corner_at_finish g hu q

theorem obstruction_is_tip (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) {u : Circle × Circle} (ends : Tips γ ρ true u)
    {x : Circle} (no : Obstructs γ ρ (γ x)) : x = u.1 ∨ x = u.2 := by
  by_contra h
  push_neg at h
  obtain ⟨b,S,d,r⟩ := prepare_sweep c inj cr ends (isCompact_singleton (x := tripleMark x))
    (by rintro _ rfl; exact triple_safe h)
  let F := fun _ : I => tripleMark x
  obtain ⟨_,_,_,hits,onto⟩ := match_on_ready r (f := F) continuous_const
    (fun _ => mem_singleton _)
  obtain ⟨p,hp⟩ := onto 0
  have g : Good γ ρ true b p := (r.2.2.2.1 _ (hits _ hp).1).1
  have data := good_data g
  have bad := no (start γ p) (mem_range_self _) (finish γ p) (mem_range_self _)
    (inj.ne (rot_ne _ g.1)) data.1 data.2
  rcases triple_hit (x := x) (p := p) (hits _ hp).2 with a|a
  · exact bad.1 (congrArg γ a)
  exact bad.2 (congrArg γ a)

theorem square_of_three_obstructions (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {x y z : Circle} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : Obstructs γ ρ (γ x)) (b : Obstructs γ ρ (γ y)) (d : Obstructs γ ρ (γ z)) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨u,e⟩ := get_tips c inj cr pos bd miss (wrap miss) true
  have ax := obstruction_is_tip c inj cr e a
  have by' := obstruction_is_tip c inj cr e b
  have cz := obstruction_is_tip c inj cr e d
  rcases ax with hx|hx
  · have hy := by'.resolve_left (fun h => xy (hx.trans h.symm))
    have hz := cz.resolve_left (fun h => xz (hx.trans h.symm))
    exact yz (hy.trans hz.symm)
  have hy := by'.resolve_right (fun h => xy (hx.trans h.symm))
  have hz := cz.resolve_right (fun h => xz (hx.trans h.symm))
  exact yz (hy.trans hz.symm)

theorem square_of_three_corners (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {x y z : Circle} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : GapCorner γ ρ (γ x)) (b : GapCorner γ ρ (γ y)) (d : GapCorner γ ρ (γ z)) :
    Exchange.HasCenteredSquare (range γ) :=
  square_of_three_obstructions c inj cr pos bd wrap xy xz yz
    (corner_obstructs a) (corner_obstructs b) (corner_obstructs d)

end SquarePeg.ArcReturn
