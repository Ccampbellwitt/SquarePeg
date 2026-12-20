import SquarePeg.ClipEdges

/-!
# The two complementary maxima and moving eccentricity

All radii have the same center. Continuous periodic curves suffice
for the maximum identity and its interior witnesses.
-/
noncomputable section
namespace SquarePeg.Run
open Set Filter Topology SidePasting

def firstRadius (γ : ℝ → ℂ) (x y : ℝ) := radius γ x y y
def otherRadius (γ : ℝ → ℂ) (x y : ℝ) := radius γ (x+1) y y
def eccentricity (γ : ℝ → ℂ) (y : ℝ) := radius γ 0 1 y

variable {γ : ℝ → ℂ} {x y z : ℝ} (c : Continuous γ) (per : Function.Periodic γ 1)

include c in
theorem radius_max (x y z : ℝ) :
    ∃ t ∈ Icc (min x y) (max x y), dist (γ t) (γ z) = radius γ x y z := by
  obtain ⟨t,m,v⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (min_le_max (a := x) (b := y)))
    (c.dist (continuous_const (y := γ z))).continuousOn
  exact ⟨t,m,le_antisymm (dist_le_radius c _ m) (radius_le fun _ e => v e)⟩

include c in
theorem radius_open (h : dist (γ x) (γ y) < radius γ x y y) :
    ∃ t ∈ Ioo (min x y) (max x y), dist (γ t) (γ y) = radius γ x y y := by
  obtain ⟨t,m,e⟩ := radius_max c x y y
  have a : t ≠ x := fun a => h.ne (a ▸ e)
  have b : t ≠ y := by
    intro r
    subst t
    rw [dist_self] at e
    exact (dist_nonneg.trans_lt h).ne e
  rcases le_total x y with l|l
  · rw [min_eq_left l,max_eq_right l] at m ⊢
    exact ⟨t,⟨lt_of_le_of_ne m.1 a.symm,lt_of_le_of_ne m.2 b⟩,e⟩
  rw [min_eq_right l,max_eq_left l] at m ⊢
  exact ⟨t,⟨lt_of_le_of_ne m.1 b.symm,lt_of_le_of_ne m.2 a⟩,e⟩

include per in
theorem one_lap (x t : ℝ) : ∃ u ∈ Ico x (x+1), γ u = γ t := by
  let n := ⌊t-x⌋
  have l : (n:ℝ) ≤ t-x := Int.floor_le _
  have k : t-x < n+1 := Int.lt_floor_add_one _
  exact ⟨t-n,⟨by linarith,by linarith⟩,by simpa using per.sub_zsmul_eq (x := t) n⟩

include c per

theorem ecc_upper (y t : ℝ) : dist (γ t) (γ y) ≤ eccentricity γ y := by
  obtain ⟨u,m,e⟩ := one_lap per 0 t
  rw [← e]
  exact dist_le_radius c _ (t := u) (by simpa using Ico_subset_Icc_self m)

theorem ecc_eq (l : x ≤ y) (u : y ≤ x+1) :
    eccentricity γ y = max (firstRadius γ x y) (otherRadius γ x y) := by
  refine le_antisymm (radius_le ?_) (max_le (radius_le fun _ _ => ecc_upper c per _ _)
    (radius_le fun _ _ => ecc_upper c per _ _))
  intro t _
  obtain ⟨w,m,e⟩ := one_lap per x t
  rw [← e]
  rcases le_total w y with a|a
  · exact le_max_of_le_left (dist_le_radius c _ (t := w)
      (by rw [min_eq_left l,max_eq_right l]; exact ⟨m.1,a⟩))
  exact le_max_of_le_right (dist_le_radius c _ (t := w)
    (by rw [min_eq_right u,max_eq_left u]; exact ⟨a,m.2.le⟩))

theorem ecc_half (y u v : ℝ) : dist (γ u) (γ v) / 2 ≤ eccentricity γ y := by
  have e := dist_triangle (γ u) (γ y) (γ v)
  rw [dist_comm (γ y)] at e
  linarith [ecc_upper c per y u,ecc_upper c per y v]

omit per in
theorem ecc_cont : Continuous (eccentricity γ) :=
  continuous_radius c continuous_const continuous_const continuous_id

end SquarePeg.Run
