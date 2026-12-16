import SquarePeg.GridAngle
import SquarePeg.GridFlux
noncomputable section

/-! Sampling a local curl condition on the regular subdivision of a cube. -/
namespace SquarePeg.Grid
open scoped unitInterval
open Finset

abbrev Cube := I × I × I

def node (n i : ℕ) : I :=
  ⟨min 1 ((i : ℝ) / n), le_min zero_le_one (by positivity), min_le_left _ _⟩

@[simp] theorem node_zero (n : ℕ) : node n 0 = 0 := by
  apply Subtype.ext
  simp [node]

theorem node_val {n i : ℕ} (hn : 0 < n) (hi : i ≤ n) :
    (node n i : ℝ) = i / (n : ℝ) := by
  exact min_eq_right ((div_le_one (by positivity : (0 : ℝ) < n)).mpr (by exact_mod_cast hi))

theorem node_last {n : ℕ} (hn : 0 < n) : node n n = 1 := by
  apply Subtype.ext
  rw [node_val hn le_rfl, div_self (by positivity)]
  rfl

theorem node_step {n i : ℕ} (hn : 0 < n) (hi : i < n) :
    dist (node n (i+1)) (node n i) = 1 / (n : ℝ) := by
  change dist (node n (i+1) : ℝ) (node n i : ℝ) = _
  rw [Real.dist_eq, node_val hn hi, node_val hn hi.le, ← sub_div]
  simp [abs_of_nonneg]

def point (n i j k : ℕ) : Cube := (node n i, node n j, node n k)

private theorem point_near {n i j k a b c : ℕ} {δ : ℝ}
    (hi : dist (node n a) (node n i) < δ)
    (hj : dist (node n b) (node n j) < δ)
    (hk : dist (node n c) (node n k) < δ) :
    dist (point n a b c) (point n i j k) < δ :=
  max_lt hi (max_lt hj hk)


/-- A face near x either has zero curl or belongs to a region of constant mask. -/
def CubeLocal (G : Cube → ℂ) (h : Cube → ℝ) (δ : ℝ) : Prop :=
  ∀ x : Cube, (∀ a b c d : Cube, dist a x < δ → dist b x < δ →
    dist c x < δ → dist d x < δ →
    (delta (G b) (G d) - delta (G a) (G c)) -
    (delta (G c) (G d) - delta (G a) (G b)) = 0) ∨
    ((∀ y, dist y x < δ → (h y < 0 ↔ h x < 0)) ∧
      x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1 ∧
      (x.1 = 0 → h x < 0) ∧ (x.1 = 1 → ¬ h x < 0))


def edge (f : I → ℂ) (n i : ℕ) : ℝ :=
  delta (f (node n i)) (f (node n (i+1)))

/-- The localized zero test forces zero total circulation on the initial face. -/
theorem cube_flux (G : Cube → ℂ) (h : Cube → ℝ) {δ : ℝ}
    (hl : CubeLocal G h δ) (n : ℕ) (hn : 0 < n) (hs : 1 / (n : ℝ) < δ) :
    (∑ k ∈ range n, (edge (fun t => G (0,1,t)) n k -
      edge (fun t => G (0,0,t)) n k)) -
    (∑ j ∈ range n, (edge (fun t => G (0,t,1)) n j -
      edge (fun t => G (0,t,0)) n j)) = 0 := by
  let P : Array := fun i j k => if h (point n i j k) < 0 then 1 else 0
  let u : Array := fun i j k => delta (G (point n i j k)) (G (point n (i+1) j k))
  let v : Array := fun i j k => delta (G (point n i j k)) (G (point n i (j+1) k))
  let w : Array := fun i j k => delta (G (point n i j k)) (G (point n i j (k+1)))
  have hd : 0 < δ := lt_trans (by positivity) hs
  have same (i : ℕ) : dist (node n i) (node n i) < δ := by simp [hd]
  have nearStep {i : ℕ} (hi : i < n) : dist (node n (i+1)) (node n i) < δ := by
    rw [node_step hn hi]
    exact hs
  let Good := fun x : Cube =>
    (∀ y, dist y x < δ → (h y < 0 ↔ h x < 0)) ∧
    x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1 ∧
    (x.1 = 0 → h x < 0) ∧ (x.1 = 1 → ¬ h x < 0)
  have good₁ (i j k : ℕ) (hj : j < n) (hk : k < n)
      (hc : curl₁ u v w i j k ≠ 0) : Good (point n i j k) := by
    refine (hl _).resolve_left fun hz => hc ?_
    exact hz (point n i j k)
      (point n i (j+1) k)
      (point n i j (k+1))
      (point n i (j+1) (k+1))
      (point_near (same i) (same j) (same k))
      (point_near (same i) (nearStep hj) (same k))
      (point_near (same i) (same j) (nearStep hk))
      (point_near (same i) (nearStep hj) (nearStep hk))
  have good₂ (i j k : ℕ) (hi : i < n) (hk : k < n)
      (hc : curl₂ u v w i j k ≠ 0) : Good (point n i j k) := by
    refine (hl _).resolve_left fun hz => hc ?_
    exact hz (point n i j k)
      (point n i j (k+1))
      (point n (i+1) j k)
      (point n (i+1) j (k+1))
      (point_near (same i) (same j) (same k))
      (point_near (same i) (same j) (nearStep hk))
      (point_near (nearStep hi) (same j) (same k))
      (point_near (nearStep hi) (same j) (nearStep hk))
  have good₃ (i j k : ℕ) (hi : i < n) (hj : j < n)
      (hc : curl₃ u v w i j k ≠ 0) : Good (point n i j k) := by
    refine (hl _).resolve_left fun hz => hc ?_
    exact hz (point n i j k)
      (point n (i+1) j k)
      (point n i (j+1) k)
      (point n (i+1) (j+1) k)
      (point_near (same i) (same j) (same k))
      (point_near (nearStep hi) (same j) (same k))
      (point_near (same i) (nearStep hj) (same k))
      (point_near (nearStep hi) (nearStep hj) (same k))
  have step := masked_flux (P := P) (u := u) (v := v) (w := w) (N := n)
    (fun i j k hi hj hk hc => by
      have hg := good₁ (i+1) j k hj hk hc
      have he := hg.1 (point n i j k)
        (point_near (by rw [dist_comm]; exact nearStep hi) (same j) (same k))
      simp only [P, he])
    (fun i j k hi hj hk hc => by
      have hg := good₂ i (j+1) k hi hk hc
      have he := hg.1 (point n i j k)
        (point_near (same i) (by rw [dist_comm]; exact nearStep hj) (same k))
      simp only [P, he])
    (fun i j k hi hj hk hc => by
      have hg := good₃ i j (k+1) hi hj hc
      have he := hg.1 (point n i j k)
        (point_near (same i) (same j) (by rw [dist_comm]; exact nearStep hk))
      simp only [P, he])
    (fun i k hi hk => by
      by_contra hc
      exact (good₂ i 0 k hi hk hc).2.1 (node_zero n))
    (fun i k hi hk => by
      by_contra hc
      exact (good₂ i n k hi hk hc).2.2.1 (node_last hn))
    (fun i j hi hj => by
      by_contra hc
      exact (good₃ i j 0 hi hj hc).2.2.2.1 (node_zero n))
    (fun i j hi hj => by
      by_contra hc
      exact (good₃ i j n hi hj hc).2.2.2.2.1 (node_last hn))
  have eq : (∑ j ∈ range n, ∑ k ∈ range n, curl₁ u v w 0 j k) = 0 := by
    trans (∑ j ∈ range n, ∑ k ∈ range n, P 0 j k * curl₁ u v w 0 j k)
    · refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      by_cases hc : curl₁ u v w 0 j k = 0
      · simp [hc]
      have hh := (good₁ 0 j k (mem_range.mp hj) (mem_range.mp hk) hc).2.2.2.2.2.1 (node_zero n)
      simp only [P, if_pos hh, one_mul]
    rw [step]
    refine sum_eq_zero fun j hj => sum_eq_zero fun k hk => ?_
    by_cases hc : curl₁ u v w n j k = 0
    · simp [hc]
    have hh := (good₁ n j k (mem_range.mp hj) (mem_range.mp hk) hc).2.2.2.2.2.2 (node_last hn)
    simp only [P, if_neg hh, zero_mul]
  rw [face_sum] at eq
  simpa only [v, w, point, node_zero, node_last hn, edge] using eq

end SquarePeg.Grid
