import SquarePeg.Miranda
import SquarePeg.CrossingMask

/-!
# A compact connected family of simultaneous zeros

Use one extra cubical coordinate to force an intermediate mask value.
This gives a crossing even when the zero sets of individual slices are
disconnected and no continuous choice of the zero is available.
-/

noncomputable section
namespace SquarePeg.Cubical
open scoped unitInterval
open Set CrossingMask

variable {ι : Type*} [Fintype ι]

/-- Regard one distinguished coordinate as a continuation parameter. -/
def split (x : Option ι → I) : I × (ι → I) := (x none, fun i => x (some i))

omit [Fintype ι] in
theorem continuous_split : Continuous (split (ι := ι)) :=
  (continuous_apply _).prodMk (continuous_pi (fun _ => continuous_apply _))

/-- Add one equation with opposite signs at the two end times. -/
theorem extra_equation {F : I × (ι → I) → ι → ℝ} (hc : Continuous F)
    (hf : ∀ t, Faces (fun x => F (t,x))) {g : I × (ι → I) → ℝ} (hg : Continuous g)
    (h₀ : ∀ x, g (0,x) ≤ 0) (h₁ : ∀ x, 0 ≤ g (1,x)) :
    ∃ p, F p = 0 ∧ g p = 0 := by
  let G : (Option ι → I) → Option ι → ℝ := fun x j => match j with
    | none => g (split x)
    | some i => F (split x) i
  have cG : Continuous G := by
    apply continuous_pi
    rintro (_|i)
    · exact hg.comp continuous_split
    exact (continuous_apply i).comp (hc.comp continuous_split)
  have faces : Faces G := by
    rintro (_|i) x
    · change (x none = 0 → g (x none,fun i => x (some i)) ≤ 0) ∧
        (x none = 1 → 0 ≤ g (x none,fun i => x (some i)))
      constructor
      · intro h; rw [h]; exact h₀ _
      · intro h; rw [h]; exact h₁ _
    · exact hf (x none) i (fun j => x (some j))
  obtain ⟨x,hx⟩ := miranda cG faces
  exact ⟨split x,funext (fun i => congrFun hx (some i)),congrFun hx none⟩

/-- The zero set contains a single compact connected set projecting
onto the full time interval. -/
theorem miranda_family {F : I × (ι → I) → ι → ℝ} (hc : Continuous F)
    (hf : ∀ t, Faces (fun x => F (t,x))) :
    Crosses {p | F p = 0} := by
  by_contra hn
  have hZ : IsCompact {p | F p = 0} := (isClosed_eq hc continuous_const).isCompact
  obtain ⟨g,hg,h₀,h₁,hz,-⟩ := mask hZ hn
  obtain ⟨p,hp,he⟩ := extra_equation hc hf (g := fun p => g p - 1/2)
    (hg.sub continuous_const) (by intro x; dsimp; rw [h₀]; norm_num) (by intro x; dsimp; rw [h₁]; norm_num)
  rcases hz p hp with h|h <;> linarith

/-- A fixed point for any continuous self-map of a finite cube. -/
theorem cube_fixed_point {f : (ι → I) → ι → I} (hc : Continuous f) :
    ∃ x, f x = x := by
  let F : (ι → I) → ι → ℝ := fun x i => (x i : ℝ) - f x i
  have hF : Continuous F := continuous_pi (fun i =>
    (continuous_subtype_val.comp (continuous_apply i)).sub
      (continuous_subtype_val.comp ((continuous_apply i).comp hc)))
  have hs : Faces F := by
    intro i x
    constructor
    · intro h
      apply sub_nonpos.mpr
      rw [h]
      exact (f x i).property.1
    · intro h
      apply sub_nonneg.mpr
      rw [h]
      exact (f x i).property.2
  obtain ⟨x,hx⟩ := miranda hF hs
  exact ⟨x,funext (fun i => Subtype.ext (sub_eq_zero.mp (congrFun hx i)).symm)⟩

end SquarePeg.Cubical
