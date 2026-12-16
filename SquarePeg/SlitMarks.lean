import SquarePeg.ShiftPin

/-! Physical distances for the marked edge, diagonal and chord probes. -/
noncomputable section
namespace SquarePeg.SlitMarks
open ShiftPin Set Complex

def A (B C : ℂ) := B + α * (C-B)
def Q (B C : ℂ) := B + β * (C-B)
def seg (X Y : ℂ) (t : ℝ) := X + t * (Y-X)
def pt (B C : ℂ) (x y : ℝ) := Q B C + ((x : ℂ) + I*y) * (C-Q B C)

variable (B C : ℂ)

theorem corners :
    pt B C 0 0 = Q B C ∧ pt B C 1 0 = C ∧
    pt B C 0 1 = B ∧ pt B C 1 1 = A B C := by
  unfold pt A Q α β
  push_cast
  refine ⟨by ring,by ring,?_,?_⟩ <;>
    linear_combination ((C-B)/2) * I_sq

theorem mix (x y u v t : ℝ) :
    seg (pt B C x y) (pt B C u v) t =
    pt B C (x+t*(u-x)) (y+t*(v-y)) := by
  unfold seg pt
  push_cast
  ring

theorem metric (x y u v : ℝ) :
    2 * ‖pt B C x y - pt B C u v‖ ^ 2 =
      ((x-u)^2+(y-v)^2) * ‖C-B‖ ^ 2 := by
  have fact : pt B C x y - pt B C u v =
      (((x-u : ℝ) : ℂ) + I*((y-v : ℝ) : ℂ)) * ((C-B) - β*(C-B)) := by
    unfold pt Q
    push_cast
    ring
  rw [fact, norm_mul, mul_pow, show ∀ a b : ℝ, 2*(a*b)=a*(2*b) from by intros; ring,
    pin_norm, Complex.sq_norm]
  congr 1
  simp [normSq_apply]
  ring

/-- The swept triangle QCA has coordinates 0 ≤ y ≤ x ≤ 1. Its
distance from B is at least half the physical diagonal length. -/
theorem sweep_bounds {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) (hx : x ≤ 1) :
    ‖C-B‖^2 ≤ 4*‖pt B C x y - B‖^2 ∧
    ‖pt B C x y - B‖^2 ≤ ‖C-B‖^2 := by
  have m := metric B C x y 0 1
  rw [(corners B C).2.2.1] at m
  have lo : 1 ≤ 2*((x-0)^2+(y-1)^2) := by
    nlinarith [sq_nonneg (x+y-1),sq_nonneg (x-y)]
  have hi : (x-0)^2+(y-1)^2 ≤ 2 := by nlinarith
  constructor
  · linarith [mul_le_mul_of_nonneg_right lo (sq_nonneg ‖C-B‖)]
  · linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg ‖C-B‖)]

def separated (d : ℝ) (X Y : ℂ) : Prop :=
  X ≠ Y ∧ d^2 * ‖C-B‖^2 ≤ 2 * ‖X-Y‖^2

private theorem apart {d x y u v : ℝ} (bc : C ≠ B) (hd : 0 < d)
    (h : d ≤ x-u ∨ d ≤ u-x ∨ d ≤ y-v ∨ d ≤ v-y) :
    separated B C d (pt B C x y) (pt B C u v) := by
  have lo : d^2 ≤ (x-u)^2+(y-v)^2 := by
    rcases h with h|h|h|h <;> nlinarith [sq_nonneg (x-u),sq_nonneg (y-v)]
  have t := mul_le_mul_of_nonneg_right lo (sq_nonneg ‖C-B‖)
  rw [← metric] at t
  refine ⟨?_,t⟩
  intro he
  rw [he,sub_self,norm_zero] at t
  have pos := mul_pos (pow_pos hd 2) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr bc)) 2)
  linarith

/-- Uniform separation from every corner and between the two marks
on any protected band. Y may be on QA or on CQ. -/
theorem marked_band {d t u : ℝ} {Y : ℂ} (bc : C ≠ B) (hd : 0 < d)
    (ht : t ∈ Icc d (1-d)) (hu : u ∈ Icc d (1-d))
    (mark : Y = seg (Q B C) (A B C) u ∨ Y = seg C (Q B C) u) :
    let X := seg C (A B C) t
    separated B C d X Y ∧
    (∀ Z ∈ ({B,C,Q B C,A B C} : Set ℂ), separated B C d X Z ∧ separated B C d Y Z) := by
  obtain ⟨q,c,b,a⟩ := corners B C
  have edge : seg C (A B C) t = pt B C 1 t := by
    simpa [a,c] using mix B C 1 0 1 1 t
  have diag : seg (Q B C) (A B C) u = pt B C u u := by
    simpa [q,a] using mix B C 0 0 1 1 u
  have base : seg C (Q B C) u = pt B C (1-u) 0 := by
    simpa [q,c,sub_eq_add_neg] using mix B C 1 0 0 0 u
  rw [diag,base] at mark
  dsimp only
  rw [edge]
  obtain ⟨ht,ht'⟩ := ht
  obtain ⟨hu,hu'⟩ := hu
  have coord (Z : ℂ) (hz : Z ∈ ({B,C,Q B C,A B C} : Set ℂ)) :
      ∃ x y : ℝ, Z = pt B C x y ∧ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) := by
    simp only [mem_insert_iff,mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact ⟨0,1,b.symm,Or.inl rfl,Or.inr rfl⟩
    · exact ⟨1,0,c.symm,Or.inr rfl,Or.inl rfl⟩
    · exact ⟨0,0,q.symm,Or.inl rfl,Or.inl rfl⟩
    · exact ⟨1,1,a.symm,Or.inr rfl,Or.inr rfl⟩
  constructor
  · rcases mark with rfl|rfl
    · exact apart B C bc hd (Or.inl (by linarith))
    · exact apart B C bc hd (Or.inr (Or.inr (Or.inl (by linarith))))
  · intro Z hz
    obtain ⟨x,y,rfl,hx,hy⟩ := coord Z hz
    constructor
    · apply apart B C bc hd
      right; right
      rcases hy with rfl|rfl
      · left; linarith
      · right; linarith
    · rcases mark with rfl|rfl <;> apply apart B C bc hd <;> rcases hx with rfl|rfl
      · left; linarith
      · right; left; linarith
      · left; linarith
      · right; left; linarith

/-- Convexity of the closed probe triangle. The whole broken path
obtained by moving the midpoint toward Q stays in this set. -/
def region : Set ℂ := {Z | ∃ x y : ℝ, 0 ≤ y ∧ y ≤ x ∧ x ≤ 1 ∧ Z = pt B C x y}

theorem region_mix {X Y : ℂ} (hx : X ∈ region B C) (hy : Y ∈ region B C)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : seg X Y t ∈ region B C := by
  obtain ⟨x,y,h₁,h₂,h₃,rfl⟩ := hx
  obtain ⟨u,v,h₄,h₅,h₆,rfl⟩ := hy
  refine ⟨_,_,?_,?_,?_,mix B C x y u v t⟩
  · nlinarith [ht.1,ht.2]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₂),
      mul_nonneg ht.1 (sub_nonneg.mpr h₅)]
  · nlinarith [ht.1,ht.2]

theorem probe_clearance {w t : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    let Z := seg (seg C (A B C) (1/2)) (Q B C) w
    ∀ X ∈ ({seg C Z t,seg Z (A B C) t} : Set ℂ),
      ‖C-B‖^2 ≤ 4*‖X-B‖^2 ∧ ‖X-B‖^2 ≤ ‖C-B‖^2 := by
  obtain ⟨q,c,_,a⟩ := corners B C
  have hC : C ∈ region B C := ⟨1,0,by norm_num,by norm_num,le_rfl,c.symm⟩
  have hA : A B C ∈ region B C := ⟨1,1,by norm_num,le_rfl,le_rfl,a.symm⟩
  have hQ : Q B C ∈ region B C := ⟨0,0,le_rfl,le_rfl,by norm_num,q.symm⟩
  have hZ := region_mix B C (region_mix B C hC hA
    (show (1/2:ℝ) ∈ Icc 0 1 by norm_num)) hQ hw
  intro Z X hX
  have inside : X ∈ region B C := by
    simp only [mem_insert_iff,mem_singleton_iff] at hX
    rcases hX with rfl|rfl
    · exact region_mix B C hC hZ ht
    · exact region_mix B C hZ hA ht
  obtain ⟨x,y,h₁,h₂,h₃,rfl⟩ := inside
  exact sweep_bounds B C h₁ h₂ h₃

end SquarePeg.SlitMarks
