import SquarePeg.ExcursionIndex

/-!
# Three targets for the winding of an excursion

The excursion and both of its short closing edges form one compact
parameter space. A push of the opposite arm into the strict right
domain avoids the excursion. Only a radius bound is needed to avoid
the closing edges, and only the starting point needs a smallness bound
depending on the particular excursion.
-/

namespace SquarePeg.ExcursionIndex
open Set RelativePhase AlignedIncidence ShiftPin
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [ConnectedSpace Y]

/-- A continuous argument of the difference, with explicit avoidance. -/
def ArgumentAt (K : X → ℂ) (z : ℂ) : Prop :=
  (∀ x, K x ≠ z) ∧ ∃ l : X → ℝ, Continuous l ∧
    ∀ x, Circle.exp (l x) = bearing (K x - z)

omit [CompactSpace X] in
private theorem argument_of_inessential {K : X → ℂ} {z : ℂ}
    (hn : ∀ x, K x ≠ z)
    (hi : ¬ Essential (∅ : Set X) (fun x => bearing (K x - z))) :
    ArgumentAt K z := by
  unfold Essential at hi
  obtain ⟨l,hl,he,_⟩ := not_not.mp hi
  exact ⟨hn,l,hl,he⟩

theorem ArgumentAt.move {K : X → ℂ} (hk : Continuous K)
    (A : Y → ℂ) (ha : Continuous A) (a p : Y)
    (miss : ∀ x y, K x ≠ A y) (start : ArgumentAt K (A a)) :
    ArgumentAt K (A p) := by
  apply argument_of_inessential (fun x => miss x p)
  intro bad
  let B := fun u : Y × X => K u.2 - A u.1
  have hb : Continuous B := by unfold B; fun_prop
  have nb (u : Y × X) : B u ≠ 0 := sub_ne_zero.mpr (miss _ _)
  obtain ⟨l,hl,he⟩ := start.2
  exact essential_homotopy bad _ (continuous_bearing hb nb) p a
    (fun _ => rfl) (fun _ => rfl) (by simp) ⟨l,hl,he,by simp⟩

/-- The small neighborhood of zero can be chosen before the right push. -/
theorem ArgumentAt.near_zero {K : X → ℂ} (hk : Continuous K)
    (h0 : ArgumentAt K 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ < ε → ArgumentAt K z := by
  have ho := (isCompact_range hk).isClosed.isOpen_compl
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho 0
    (show 0 ∈ (range K)ᶜ from fun ⟨x,hx⟩ => h0.1 x hx)
  refine ⟨ε,hε,?_⟩
  intro z hz
  let L := fun t : I => (t.val : ℂ) * z
  have hl : Continuous L := by unfold L; fun_prop
  have hmiss (x : X) (t : I) : K x ≠ L t := by
    intro he
    apply hsub (a := L t) _ ⟨x,he⟩
    rw [Metric.mem_ball,dist_zero_right]
    unfold L
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hz
  simpa [L] using ArgumentAt.move hk L hl 0 1 hmiss (by simpa [L] using h0)

/-- For P = F p, lift at iP and (1+i)P, and at the endpoint of
any sufficiently small right push of αF. The push bound is stated
as a direct norm inequality so the same proof allows other paths. -/
theorem excursion_targets (K : X → ℂ) (F : Y → ℂ) (ρ : ℂ → ℝ)
    (hk : Continuous K) (hf : Continuous F) (hc : Continuous ρ)
    (a p : Y) (ha : F a = 0) {s h : ℝ} (hh : 0 < h)
    (bound : ∀ y, ‖F y‖ ≤ s)
    (gap : s + 2*h ≤ ‖F p - Complex.I * F p‖)
    (axis : ∀ y, 0 ≤ ρ (β * F y))
    (arc : ∀ x, ‖K x - F p‖ < h ∨
      (ρ (K x) = 0 ∧ ρ (α * K x + β * F p) ≤ 0 ∧ 0 ≤ ρ (α * K x) ∧
        ∀ y, ρ (α * K x + β * F y) = 0 → ‖K x - F y‖ < h)) :
    ArgumentAt K (Complex.I * F p) ∧ ArgumentAt K ((1 + Complex.I) * F p) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ A : Y → ℂ, Continuous A → ‖A a‖ < ε →
      (∀ y, ρ (A y) < 0) → (∀ y, ‖A y‖ + h ≤ ‖F p‖) → ArgumentAt K (A p) := by
  let P := F p
  let Z := fun y => Complex.I * (P - F y)
  have hz : Continuous Z := by unfold Z; fun_prop
  have miss (x : X) (y : Y) : K x ≠ Z y := by
    intro eq
    have close : ‖K x - P‖ < h := by
      rcases arc x with hx|⟨_,hp,_,short⟩
      · exact hx
      have id : α * K x + β * F p = β * F y := by
        rw [eq]
        unfold Z P α β
        linear_combination ((F p - F y)/2) * Complex.I_sq
      exact short p (le_antisymm hp (id.symm ▸ axis y))
    rw [eq] at close
    have h₁ : ‖Complex.I * P - Z y‖ = ‖F y‖ := by
      rw [show Complex.I * P - Z y = Complex.I * F y by unfold Z; ring,
        norm_mul,Complex.norm_I,one_mul]
    have h₂ := norm_sub_le (P - Z y) (Complex.I * P - Z y)
    rw [sub_sub_sub_cancel_right, h₁, norm_sub_rev P (Z y)] at h₂
    change s + 2*h ≤ ‖P - Complex.I * P‖ at gap
    linarith [bound y]
  have h0 : ArgumentAt K 0 := by
    apply argument_of_inessential
    · intro x
      simpa [Z,P] using miss x p
    simpa using excursion_index K F ρ hk hf hc a p ha hh bound gap axis (by
      intro x
      exact (arc x).imp_right And.right)
  refine ⟨?_,?_,?_⟩
  · simpa [Z,P,ha] using ArgumentAt.move hk Z hz p a miss (by simpa [Z,P] using h0)
  · have far : s + 2*h ≤ ‖(1 + Complex.I) * F p‖ := by
      rw [show (1 + Complex.I) * F p = Complex.I * (F p - Complex.I * F p) by
            linear_combination F p * Complex.I_sq,
          norm_mul,Complex.norm_I,one_mul]
      exact gap
    have small (x : X) : ‖K x‖ < ‖(1 + Complex.I) * F p‖ := by
      have near : ∃ y, ‖K x - F y‖ < h := by
        rcases arc x with hx|⟨_,hp,h₀,short⟩
        · exact ⟨p,hx⟩
        have cont : Continuous (fun y => ρ (α * K x + β * F y)) := by fun_prop
        obtain ⟨y,hy⟩ := intermediate_value_univ p a cont
          (show (0:ℝ) ∈ Icc (ρ (α * K x + β * F p)) (ρ (α * K x + β * F a)) from
            ⟨hp,by simpa [ha] using h₀⟩)
        exact ⟨y,short y hy⟩
      obtain ⟨y,hy⟩ := near
      linarith [norm_sub_norm_le (K x) (F y),bound y]
    exact argument_of_inessential (fun x eq => (small x).ne (congrArg norm eq))
      (outside_disk K hk 0 _ (by simpa using small))
  · obtain ⟨ε,hε,hnear⟩ := ArgumentAt.near_zero hk h0
    refine ⟨ε,hε,?_⟩
    intro A hA hstart right radius
    refine ArgumentAt.move hk A hA a p ?_ (hnear _ hstart)
    intro x y eq
    rcases arc x with hx|⟨he,_⟩
    · rw [eq,norm_sub_rev] at hx
      linarith [norm_sub_norm_le (F p) (A y),radius y]
    · rw [eq] at he
      exact (right y).ne he

omit [TopologicalSpace Y] [ConnectedSpace Y] in
/-- Convert the endpoint and radius conditions into one uniform
tolerance for a perturbation of the rotated arm. -/
theorem push_tolerance (F : Y → ℂ) (a p : Y) (ha : F a = 0)
    {s h ε : ℝ} (bound : ∀ y, ‖F y‖ ≤ s) (hε : 0 < ε)
    (margin : ‖α‖ * s + h < ‖F p‖) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Y → ℂ, (∀ y, ‖A y - α * F y‖ < δ) →
      ‖A a‖ < ε ∧ ∀ y, ‖A y‖ + h ≤ ‖F p‖ := by
  refine ⟨min ε (‖F p‖ - (‖α‖ * s + h)), lt_min hε (sub_pos.mpr margin), ?_⟩
  intro A H
  constructor
  · simpa [ha] using (lt_min_iff.mp (H a)).1
  · intro y
    have hn := norm_sub_norm_le (A y) (α * F y)
    rw [norm_mul] at hn
    linarith [(lt_min_iff.mp (H y)).2, mul_le_mul_of_nonneg_left (bound y) (norm_nonneg α)]

end SquarePeg.ExcursionIndex
