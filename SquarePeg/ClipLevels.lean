import SquarePeg.ClipRatios

/-!
# Exact levels up to and including minimum eccentricity

For a prescribed first radius f(b) ≤ E(b), use the *ratio* f(b)/E(b).
This also handles equality. At the resulting contact the other
radius always equals E(b).
-/
noncomputable section
namespace SquarePeg.Run.Carrier
open Set Filter Topology Real

variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g : Plane → ℝ}
    {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}
    (h : Carrier γ ρ F g j k p q T K)
include h

theorem prescribed {f : ℝ → ℝ} (cf : Continuous f) {d : ℝ} (hd : 0 < d)
    (lo : ∀ y, d ≤ f y) (hi : ∀ y, f y ≤ eccentricity γ y) :
    ∃ z ∈ K, firstRadius γ (g z) z.2 = f z.2 ∧
      otherRadius γ (g z) z.2 = eccentricity γ z.2 ∧ StrictAt γ (g z) z.1 z.2 := by
  have e (y) := hd.trans_le ((lo y).trans (hi y))
  have b (y) : eccentricity γ y ≤ 2 * eccentricity γ 0 := by
    apply radius_le
    intro t _
    have a := dist_triangle (γ t) (γ 0) (γ y)
    rw [dist_comm (γ 0)] at a
    linarith [ecc_upper h.scan.curve h.scan.per 0 t,ecc_upper h.scan.curve h.scan.per 0 y]
  let u := fun y => f y / eccentricity γ y
  have cu : Continuous u := cf.div (ecc_cont h.scan.curve) (fun _ => (e _).ne')
  have v (y) : u y ≤ 1 := (div_le_one (e y)).mpr (hi y)
  have p := div_pos hd (mul_pos (by norm_num : (0:ℝ) < 2) (e 0))
  have lt : 1 < √2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  obtain ⟨z,m,r,s⟩ := h.moving_ratio cu p
    (fun y => div_le_div₀ (hd.le.trans (lo y)) (lo y) (e y) (b y))
    (fun y => (v y).trans_lt lt)
  obtain ⟨l,a,t,_⟩ := h.data m
  have nm : 0 ≤ otherRadius γ (g z) z.2 :=
    dist_nonneg.trans (dist_le_radius h.scan.curve _ (t := z.2)
      ⟨min_le_right ..,le_max_right ..⟩)
  have q := r.trans_le (mul_le_of_le_one_left nm (v z.2))
  have w := (ecc_eq h.scan.curve h.scan.per (l.trans a).le t.le).trans (max_eq_right q)
  refine ⟨z,m,?_,w.symm,s⟩
  rw [r,← w]
  exact div_mul_cancel₀ _ (e z.2).ne'

theorem levels {d : ℝ} (hd : 0 < d) (hi : ∀ y, d ≤ eccentricity γ y) :
    ∃ z ∈ K, firstRadius γ (g z) z.2 = d ∧
      otherRadius γ (g z) z.2 = eccentricity γ z.2 ∧ StrictAt γ (g z) z.1 z.2 :=
  h.prescribed continuous_const hd (fun _ => le_rfl) hi

theorem half_chord {d u v : ℝ} (hd : 0 < d) (hi : d ≤ dist (γ u) (γ v) / 2) :
    ∃ z ∈ K, firstRadius γ (g z) z.2 = d ∧
      otherRadius γ (g z) z.2 = eccentricity γ z.2 ∧ StrictAt γ (g z) z.1 z.2 :=
  h.levels hd (fun y => hi.trans (ecc_half h.scan.curve h.scan.per y _ _))

end SquarePeg.Run.Carrier
