import SquarePeg.ExteriorFrame

/-! Support and far-field exclusions for the exterior sweep. -/
namespace SquarePeg.Support
open Set Exchange AlignedIncidence SideIndex
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool} {n : Circle}
  {Q : ℂ} {C : I → ℂ} {W : ℝ}

theorem test_zero_iff (rev : Bool) (ρ : ℂ → ℝ) (P C : ℂ) :
    test rev ρ P C = 0 ↔ ρ (cornerB rev P C) = 0 ∧ ρ (cornerM rev P C) = 0 := by
  cases rev <;> simp [test, cornerB, cornerM, Complex.ext_iff,
    (probe_coords ρ P C).1, (probe_coords ρ P C).2,
    (probe_coords ρ C P).1, (probe_coords ρ C P).2, and_comm]

theorem cornerM_eq (rev : Bool) (P C : ℂ) :
    cornerM rev P C = C + cornerB rev P C - P := by
  cases rev <;> simp [cornerB, cornerM, first, second] <;> ring

theorem corner_depth (rev : Bool) (n : Circle) (P C Q : ℂ) :
    depth n (cornerM rev P C - Q) =
    depth n (C - Q) + depth n (cornerB rev P C - Q) - depth n (P - Q) := by
  simp only [cornerM_eq, depth, sub_div, add_div, Complex.sub_re, Complex.add_re]
  ring

theorem corner_dist (rev : Bool) (P C : ℂ) :
    ‖cornerM rev P C - C‖ = ‖P - C‖ := by
  cases rev <;> simp [cornerM, first, second, norm_mul, norm_sub_rev C P]

theorem Defining.probe_ne (d : Defining γ ρ) (miss : ¬ HasCenteredSquare (range γ))
    {P C : ℂ} (hp : P ∈ range γ) (hc : C ∈ range γ) (hne : P ≠ C) :
    probe ρ P C ≠ 0 := by
  intro eq
  obtain ⟨e,f⟩ := probe_coords ρ P C
  rw [eq,Complex.zero_re] at e
  rw [eq,Complex.zero_im] at f
  have per : first P C - C = Complex.I * (second P C - P) := by
    unfold first second
    linear_combination (P - C) * Complex.I_sq
  have neq : second P C - P ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at per
    unfold first at per
    unfold second at hz
    exact hne (sub_eq_zero.mp (by linear_combination (per - hz) / 2))
  exact miss (square_of_centered_diagonals hp hc ((d.zero _).mp f.symm)
    ((d.zero _).mp e.symm) neq per (by unfold first second; ring))

theorem Defining.test_ne (d : Defining γ ρ) (miss : ¬ HasCenteredSquare (range γ))
    (rev : Bool) {P C : ℂ} (hp : P ∈ range γ) (hc : C ∈ range γ) (hne : P ≠ C) :
    test rev ρ P C ≠ 0 := by
  unfold test
  split
  · exact d.probe_ne miss hc hp hne.symm
  · exact d.probe_ne miss hp hc hne

theorem test_avoid {P C : ℂ}
    (h : ¬ (0 ≤ ρ (cornerB rev P C) ∧ 0 ≤ ρ (cornerM rev P C))) :
    test rev ρ P C ≠ 0 ∧ bearing (test rev ρ P C) ≠ 1 := by
  constructor
  · intro eq
    obtain ⟨a,b⟩ := (test_zero_iff rev ρ P C).mp eq
    exact h ⟨a.ge,b.ge⟩
  intro eq
  have k := Exchange.radial (test rev ρ P C)
  rw [eq, Circle.coe_one, mul_one] at k
  have a : 0 ≤ (test rev ρ P C).re := by rw [← k, Complex.ofReal_re]; positivity
  have b : 0 ≤ (test rev ρ P C).im := by rw [← k, Complex.ofReal_im]
  apply h
  cases rev <;> simp only [test, cornerB, cornerM, Bool.false_eq_true, if_false, if_true,
    (probe_coords ρ P C).1, (probe_coords ρ P C).2,
    (probe_coords ρ C P).1, (probe_coords ρ C P).2] at a b ⊢
  · exact ⟨a,b⟩
  · exact ⟨b,a⟩

theorem Frame.strict_strip (g : Frame γ ρ rev n Q C W) (d : Defining γ ρ)
    {z : ℂ} (hz : 0 < ρ z) : -W < depth n (z - Q) ∧ depth n (z - Q) < 0 := by
  obtain ⟨a,b,ha,hb,la,lb⟩ := perturb d n hz
  have lo := (g.strip a ha).1
  have hi := (g.strip b hb).2
  rw [depth_sub] at lo hi ⊢
  constructor <;> linarith

theorem Frame.end_avoid (g : Frame γ ρ rev n Q C W) (d : Defining γ ρ)
    (miss : ¬ HasCenteredSquare (range γ)) {s : I} (hs : depth n (C s - Q) = -W)
    {P : ℂ} (hp : P = Q ∨ 0 < depth n (P-Q)) :
    test rev ρ P (C s) ≠ 0 ∧ bearing (test rev ρ P (C s)) ≠ 1 := by
  apply test_avoid
  rintro ⟨a,b⟩
  have lo := (g.strip _ b).1
  have hi := (g.strip _ a).2
  have eq := corner_depth rev n P (C s) Q
  rcases hp with rfl | pos
  · rw [depth_sub n P P, sub_self] at eq
    have ne : P ≠ C s := by
      intro same
      have lt := g.width s
      rw [depth_sub, same, sub_self] at lt
      exact lt_irrefl _ lt
    apply d.test_ne miss rev g.anchor (g.mark s) ne
    rw [test_zero_iff]
    constructor
    · exact le_antisymm (le_of_not_gt fun h => by linarith [(g.strict_strip d h).2]) a
    · exact le_antisymm (le_of_not_gt fun h => by linarith [(g.strict_strip d h).1]) b
  · linarith

theorem Frame.far_avoid (g : Frame γ ρ rev n Q C W) (d : Defining γ ρ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (P : ℂ) (s : I), R ≤ ‖P-Q‖ →
      test rev ρ P (C s) ≠ 0 ∧ bearing (test rev ρ P (C s)) ≠ 1 := by
  obtain ⟨z,_,bound⟩ := d.region.exists_isMaxOn ⟨Q,((d.zero Q).mpr g.anchor).ge⟩
    (show Continuous (fun x : ℂ => ‖x - Q‖) by fun_prop).continuousOn
  refine ⟨3 * ‖z - Q‖ + 1, by positivity, fun P s far => test_avoid ?_⟩
  rintro ⟨_,b⟩
  have hc : ‖C s - Q‖ ≤ ‖z - Q‖ := bound ((d.zero _).mpr (g.mark s)).ge
  have hm : ‖cornerM rev P (C s) - Q‖ ≤ ‖z - Q‖ := bound b
  have tri := dist_triangle (cornerM rev P (C s)) Q (C s)
  have tri2 := dist_triangle P (C s) Q
  simp only [dist_eq_norm] at tri tri2
  rw [corner_dist, norm_sub_rev Q (C s)] at tri
  linarith

end SquarePeg.Support
