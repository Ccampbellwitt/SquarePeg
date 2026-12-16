import SquarePeg.BandLift

/-! # A common argument on compact tests despite intervening zeros

The ambient map on a contractible space need not avoid zero.
If arbitrarily close continuous approximations avoid zero everywhere,
the direction lifts simultaneously on any compact zero-free subset.
-/

namespace SquarePeg.Exchange
open Set RelativePhase
open scoped unitInterval

private noncomputable def direction (z : ℂ) (h : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,
      div_self (norm_ne_zero_iff.mpr h)])⟩

private theorem cont_direction {X : Type*} [TopologicalSpace X]
    {f : X → ℂ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Continuous (fun x => direction (f x) (hn x)) := by
  apply Continuous.subtype_mk
  exact hf.div (Complex.continuous_ofReal.comp hf.norm) (fun x =>
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))

/-- Allow variable displacements. In a Jordan chart two images in opposite
closed domains can be pushed into the two open domains separately,
giving nonvanishing approximations to their difference. -/
theorem approximation_lift {X : Type*} [MetricSpace X]
    (H : I × X → X) (hH : Continuous H) (p : X)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = p)
    (f : X → ℂ) (hf : Continuous f)
    (avoid : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Continuous g ∧
      (∀ x, g x ≠ 0) ∧ ∀ x, ‖f x - g x‖ < ε)
    {K : Set X} (hc : IsCompact K) (hne : K.Nonempty) (free : ∀ x ∈ K, f x ≠ 0) :
    ∃ l : ↥K → ℝ, Continuous l ∧
      ∀ x : ↥K, (Circle.exp (l x) : ℂ) = f x / (‖f x‖ : ℂ) := by
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hc
  obtain ⟨y,hy,low⟩ := hc.exists_isMinOn hne hf.norm.continuousOn
  obtain ⟨g,hg,ng,near⟩ := avoid _ (norm_pos_iff.mpr (free _ hy))
  let D := fun x => direction (g x) (ng x)
  obtain ⟨l,hl,el⟩ := contraction_lift H hH p h0 h1 D (cont_direction hg ng)
  let u := fun q : I × ↥K => f q.2 - (q.1.val : ℂ) * (f q.2 - g q.2)
  have hu : Continuous u := by unfold u; fun_prop
  have nu (q : I × ↥K) : u q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    have hi : ‖f q.2‖ ≤ ‖f q.2 - g q.2‖ := by
      calc
        _ = ‖(q.1.val : ℂ) * (f q.2 - g q.2)‖ := congrArg norm e
        _ ≤ _ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg q.1.property.1]
          exact mul_le_of_le_one_left (norm_nonneg _) q.1.property.2
    exact not_le.mpr (near q.2) ((show ‖f y‖ ≤ ‖f q.2‖ from low q.2.property).trans hi)
  let F := fun x : ↥K => direction (f x) (free _ x.property)
  have h : ¬ Essential (∅ : Set ↥K) F := by
    intro he
    have h' : Essential ∅ (fun x : ↥K => D x) := by
      apply essential_homotopy he _ (cont_direction hu nu) 0 1 _ _ (by simp)
      · intro x
        apply Subtype.ext
        simp [u,direction,F]
      · intro x
        apply Subtype.ext
        simp [u,direction,D]
    exact h' ⟨fun x => l x,hl.comp continuous_subtype_val,fun x => el x,by simp⟩
  obtain ⟨w,hw,ew,_⟩ := not_not.mp h
  exact ⟨w,hw,fun x => by rw [ew]; rfl⟩

/-- For example take K to be two first-hit paths and the two axis
segments joining their endpoints. A single lift on K keeps the
full-turn correction consistent at the two radii. -/
theorem avoiding_lift {X : Type*} [MetricSpace X]
    (H : I × X → X) (hH : Continuous H) (p : X)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = p)
    (f : X → ℂ) (hf : Continuous f)
    (avoid : ∀ ε : ℝ, 0 < ε → ∃ a : ℂ, ‖a‖ < ε ∧ ∀ x, f x ≠ a)
    {K : Set X} (hc : IsCompact K) (hne : K.Nonempty) (free : ∀ x ∈ K, f x ≠ 0) :
    ∃ l : ↥K → ℝ, Continuous l ∧
      ∀ x : ↥K, (Circle.exp (l x) : ℂ) = f x / (‖f x‖ : ℂ) := by
  apply approximation_lift H hH p h0 h1 f hf _ hc hne free
  intro ε hε
  obtain ⟨a,ha,miss⟩ := avoid ε hε
  exact ⟨fun x => f x - a, hf.sub continuous_const,
    fun x => sub_ne_zero.mpr (miss x), fun x => by simpa using ha⟩

end SquarePeg.Exchange
