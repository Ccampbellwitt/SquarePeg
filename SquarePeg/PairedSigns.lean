import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Sqrt

/-! Positive-size geometry of the moving-target argument. The degree
construction and localization of the contact families are on paper. -/
noncomputable section
namespace SquarePeg.PairedSigns

/-- The two contact roles yield the same square when their ordered
bases agree. Neither a reversal nor a shared single mark is used. -/
theorem complementary_pair {Γ : Set ℂ} {X Y U V : ℂ}
    (hx : X ∈ Γ) (hy : Y ∈ Γ) (ne : X ≠ Y)
    (first : Y - Complex.I * (X-Y) ∈ Γ)
    (second : U - Complex.I * (U-V) ∈ Γ)
    (matchX : U = X) (matchY : V = Y) :
    ∃ p d : ℂ, d ≠ 0 ∧ p ∈ Γ ∧ p+d ∈ Γ ∧
      p+d+Complex.I*d ∈ Γ ∧ p+Complex.I*d ∈ Γ := by
  subst U V
  refine ⟨X,Y-X,sub_ne_zero.mpr ne.symm,hx,?_,?_,?_⟩
  · simpa using hy
  · convert first using 1
    ring
  · convert second using 1
    ring

/-- With the midpoint condition, the first diagonal equation forces
the second, including for a collinear configuration. -/
theorem second_diagonal {X Y Z W : ℂ}
    (p : W = X+Z-Y) (h : ‖X-Z‖^2 = 2*‖Y-Z‖^2) :
    ‖Y-W‖^2 = 2*‖X-Y‖^2 := by
  subst W
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at *
  linarith

/-- Along the target circle equality of the two sides forces a signed
quarter turn. The sides here are normalized by the diagonal XZ. -/
theorem square_targets {x y : ℝ}
    (target : x^2+y^2 = 1/2)
    (equal : (1-x)^2+y^2 = x^2+y^2) :
    x = 1/2 ∧ (y = 1/2 ∨ y = -(1/2)) := by
  have hx : x = 1/2 := by linarith
  subst x
  have h : (y-1/2)*(y+1/2) = 0 := by linarith
  refine ⟨rfl, ?_⟩
  rcases mul_eq_zero.mp h with h' | h'
  · left; linarith
  · right; linarith

/-- Sharp side comparison by applying triangle inequalities to XZ. -/
theorem side_bounds {L M : ℝ} (lo : L ≤ M + Real.sqrt 2 * M)
    (hi : Real.sqrt 2 * M ≤ L + M) :
    (Real.sqrt 2 - 1)*L ≤ M ∧ M ≤ (Real.sqrt 2+1)*L := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have pos : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  have cancel : (Real.sqrt 2 - 1)*(Real.sqrt 2+1) = 1 := by linarith
  constructor
  · calc
      _ ≤ (Real.sqrt 2-1)*(M + Real.sqrt 2*M) :=
        mul_le_mul_of_nonneg_left lo (by linarith)
      _ = (Real.sqrt 2 - 1)*(Real.sqrt 2+1)*M := by ring
      _ = M := by rw [cancel,one_mul]
  · calc
      M = (Real.sqrt 2 - 1)*(Real.sqrt 2+1)*M := by rw [cancel,one_mul]
      _ = (Real.sqrt 2+1)*(Real.sqrt 2*M - M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- A connected passage at fixed first side must have a genuine
fourth contact with a positive second side. -/
theorem fourth_contact {T : Type*} [TopologicalSpace T] {K : Set T}
    {f : T → ℝ} {a b : T} {L : ℝ} (hc : IsPreconnected K)
    (cont : ContinuousOn f K) (ha : a ∈ K) (hb : b ∈ K)
    (fa : f a < 0) (fb : 0 < f b) (pos : 0 < L)
    {M : T → ℝ} (bounds : ∀ z ∈ K, (Real.sqrt 2 - 1)*L ≤ M z) :
    ∃ z ∈ K, f z = 0 ∧ 0 < M z := by
  obtain ⟨z,hz,hit⟩ := hc.intermediate_value ha hb cont
    (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨fa.le,fb.le⟩)
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have p : 0 < Real.sqrt 2 - 1 := by nlinarith [Real.sqrt_nonneg (2:ℝ)]
  exact ⟨z,hz,hit,(mul_pos p pos).trans_le (bounds z hz)⟩

/-- A change of the longer side on one connected four-contact family
forces the remaining equality. -/
theorem equal_on_one_family {T : Type*} [TopologicalSpace T] {K : Set T}
    {L M : T → ℝ} {a b : T} (hc : IsPreconnected K)
    (cl : ContinuousOn L K) (cm : ContinuousOn M K)
    (ha : a ∈ K) (hb : b ∈ K) (sa : L a < M a) (sb : M b < L b)
    (pos : ∀ x ∈ K, 0 < L x) : ∃ x ∈ K, L x = M x ∧ 0 < L x := by
  obtain ⟨x,hx,eq⟩ := hc.intermediate_value₂ ha hb cl cm sa.le sb.le
  exact ⟨x,hx,eq,pos x hx⟩

/-- Normalize X=1, Y=0. A deformed third mark (x,y) runs on the
circle centered at -1. The complementary square contact (1,-1)
stays strictly away from it, and all four marks are distinct. -/
theorem extra_mark {x y : ℝ} (h : (1-x)^2+y^2 = 2*(x^2+y^2)) :
    (x+1)^2+y^2 = 2 ∧ 1/2 < (x-1)^2+(y+1)^2 ∧
    1/6 < x^2+y^2 ∧ 1/3 < (x-1)^2+y^2 := by
  have circle : (x+1)^2+y^2 = 2 := by linarith
  have bound : (2*(x+1)-y)^2 ≤ 10 := by
    nlinarith [sq_nonneg (x+1+2*y)]
  have lin : 2*(x+1)-y < 13/4 := by
    nlinarith [sq_nonneg (2*(x+1)-y-13/4)]
  have low : x+1 < 17/12 := by
    nlinarith [sq_nonneg y, sq_nonneg (x+1-17/12)]
  refine ⟨circle, ?_, ?_, ?_⟩ <;> linarith

/-- Fix a base and demand the *other* square prediction. At the
only possible zero of the squared distance error, the extra mark
equals the missing vertex in the original orientation. -/
theorem missing_position {x y : ℝ} :
    x^2+(y+1)^2 = 0 ↔ x = 0 ∧ y = -1 := by
  constructor
  · intro h
    have hx : x^2 = 0 := by nlinarith [sq_nonneg (y+1)]
    have hy : (y+1)^2 = 0 := by linarith
    exact ⟨sq_eq_zero_iff.mp hx, by linarith [sq_eq_zero_iff.mp hy]⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

end SquarePeg.PairedSigns
