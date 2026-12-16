import SquarePeg.AlignedIncidence
import SquarePeg.ShiftPin

/-!
# A two-disk obstruction for the winding of a closed excursion

A negative excursion lies near the initial opposite arm by the scalar
sign change along that arm. Were its winding nonzero, winding around
a moving target would force the same loop into a second disk.
-/

namespace SquarePeg.ExcursionIndex
open Set RelativePhase AlignedIncidence ShiftPin
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [ConnectedSpace Y]

/-- Essential winding about z precludes confinement to an open disk
centered at c with z on its boundary. -/
theorem outside_disk (K : X → ℂ) (hc : Continuous K) (c z : ℂ)
    (inside : ∀ x, ‖K x - c‖ < ‖z - c‖) :
    ¬ Essential (∅ : Set X) (fun x => bearing (K x - z)) := by
  let B := fun p : I × X => (p.1.val : ℂ) * (K p.2 - c) - (z - c)
  have hb : Continuous B := by unfold B; fun_prop
  have nb (p : I × X) : B p ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    apply not_lt_of_ge _ (inside p.2)
    calc
      _ = ‖(p.1.val : ℂ) * (K p.2 - c)‖ := congrArg norm eq.symm
      _ ≤ _ := by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p.1.property.1]
        exact mul_le_of_le_one_left (norm_nonneg _) p.1.property.2
  intro bad
  have h : Essential (∅ : Set X) (fun _ => bearing (-(z-c))) :=
    essential_homotopy bad _ (continuous_bearing hb nb) 1 0
      (fun x => by simp [B]) (fun x => by simp [B]) (by simp)
  exact h ⟨fun _ => Complex.arg (-(z-c)),continuous_const,fun _ => rfl,by simp⟩

/-- The loop consists of a nonpositive excursion and closing edges
within h of P. The opposite arm covers the origin and P. Long roots
are excluded only on the product of the loop's nonpositive part with
that arm. The common bound s need not be attained at P. -/
theorem excursion_index (K : X → ℂ) (F : Y → ℂ) (ρ : ℂ → ℝ)
    (hk : Continuous K) (hf : Continuous F) (hc : Continuous ρ)
    (a p : Y) (ha : F a = 0) {s h : ℝ} (hh : 0 < h)
    (bound : ∀ y, ‖F y‖ ≤ s)
    (gap : s + 2*h ≤ ‖F p - Complex.I * F p‖)
    (axis : ∀ y, 0 ≤ ρ (β * F y))
    (arc : ∀ x, ‖K x - F p‖ < h ∨
      (ρ (α * K x + β * F p) ≤ 0 ∧ 0 ≤ ρ (α * K x) ∧
        ∀ y, ρ (α * K x + β * F y) = 0 → ‖K x - F y‖ < h)) :
    ¬ Essential (∅ : Set X) (fun x => bearing (K x)) := by
  let P := F p
  have near (x : X) : ∃ y, ‖K x - F y‖ < h := by
    rcases arc x with hx|⟨hp,h0,short⟩
    · exact ⟨p,hx⟩
    have cont : Continuous (fun y => ρ (α * K x + β * F y)) := by fun_prop
    obtain ⟨y,hy⟩ := intermediate_value_univ p a cont
      (show (0:ℝ) ∈ Icc (ρ (α * K x + β * F p)) (ρ (α * K x + β * F a)) from
        ⟨hp,by simpa [ha] using h0⟩)
    exact ⟨y,short y hy⟩
  let Z := fun y => Complex.I * (P - F y)
  have hz : Continuous Z := by unfold Z; fun_prop
  have nz (y : Y) : ‖Z y‖ = ‖P - F y‖ := by
    simp [Z,norm_mul]
  have far (y : Y) : h < ‖Z y - P‖ := by
    have h₁ : ‖Complex.I * P - Z y‖ = ‖F y‖ := by
      rw [show Complex.I * P - Z y = Complex.I * F y by unfold Z; ring,
        norm_mul,Complex.norm_I,one_mul]
    have h₂ := norm_sub_le (P - Z y) (Complex.I * P - Z y)
    rw [sub_sub_sub_cancel_right, h₁, norm_sub_rev P (Z y)] at h₂
    change s + 2*h ≤ ‖P - Complex.I * P‖ at gap
    linarith [bound y]
  have miss (x : X) (y : Y) : K x ≠ Z y := by
    intro eq
    have close : ‖K x - P‖ < h := by
      rcases arc x with hx|⟨hp,_,short⟩
      · exact hx
      have id : α * K x + β * F p = β * F y := by
        rw [eq]
        unfold Z P α β
        linear_combination ((F p - F y)/2) * Complex.I_sq
      exact short p (le_antisymm hp (id.symm ▸ axis y))
    rw [eq] at close
    exact not_lt_of_ge (far y).le close
  intro bad
  let B := fun u : Y × X => K u.2 - Z u.1
  have hb : Continuous B := by unfold B; fun_prop
  have nb (u : Y × X) : B u ≠ 0 := sub_ne_zero.mpr (miss _ _)
  have wind (y : Y) : Essential (∅ : Set X) (fun x => bearing (K x - Z y)) :=
    essential_homotopy bad _ (continuous_bearing hb nb) p y
      (fun x => by simp [B,Z,P]) (fun _ => rfl) (by simp)
  have disk (y : Y) : ‖P - F y‖ < s + h := by
    apply lt_of_not_ge
    intro lo
    refine outside_disk K hk 0 (Z y) ?_ (wind y)
    intro x
    obtain ⟨w,hw⟩ := near x
    rw [sub_zero,sub_zero,nz]
    linarith [norm_sub_norm_le (K x) (F w),bound w]
  refine outside_disk K hk P (Z a) ?_ (wind a)
  intro x
  obtain ⟨y,hy⟩ := near x
  have hi := norm_sub_le (K x - F y) (P - F y)
  rw [sub_sub_sub_cancel_right] at hi
  rw [norm_sub_rev (Z a),show Z a = Complex.I * P by simp [Z,ha]]
  change s + 2*h ≤ ‖P - Complex.I * P‖ at gap
  linarith [disk y]

end SquarePeg.ExcursionIndex
