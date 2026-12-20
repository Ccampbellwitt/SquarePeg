import SquarePeg.TransportSeparator
import Mathlib.Topology.ContinuousMap.Compact

/-! A single component meets every path, including all arbitrarily narrow detours. -/
noncomputable section
namespace SquarePeg.Transport
open Set
open scoped unitInterval

variable {B : Set ℂ}

def Blocks (K B : Set ℂ) (p q : ℂ) :=
  ∀ g : I → ℂ, Continuous g → g 0 = p → g 1 = q → (∀ t, g t ∈ B) → ∃ t, g t ∈ K

theorem restrict_sign (h : Convex ℝ B) (k : IsCompact B)
    {p q : ℂ} (a : p ∈ B) (b : q ∈ B)
    {f : ℂ → ℝ} (c : Continuous f) (l : f p ≤ 0) (r : 0 ≤ f q) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧ (∀ x ∈ K, x ∈ B ∧ f x = 0) ∧
      Blocks K B p q := by
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp k
  let S := {v : C(I,B) | (v 0).val = p ∧ (v 1).val = q}
  let m : C(I,B) := ⟨fun t => ⟨Path.segment p q t,h.lineMap_mem a b t.property⟩,
    (Path.segment p q).continuous.subtype_mk _⟩
  have u : m ∈ S := ⟨(Path.segment p q).source,(Path.segment p q).target⟩
  let w := f ∘ (Subtype.val : B → ℂ)
  have e (j : C(I,B)) (t : j ∈ S) : w (j 0) ≤ 0 ∧ 0 ≤ w (j 1) := by
    simpa only [w,Function.comp_apply,t.1,t.2] using And.intro l r
  have join (j : S) : ∃ H : C(I,C(I,B)), H 0 = m ∧ H 1 = j.val ∧
      ∀ t, w (H t 0) ≤ 0 ∧ 0 ≤ w (H t 1) := by
    let F : I × I → B := fun y =>
      ⟨AffineMap.lineMap (m y.2).val (j.val y.2).val y.1.val,
        h.lineMap_mem (m y.2).property (j.val y.2).property y.1.property⟩
    have cf : Continuous F := by
      apply Continuous.subtype_mk
      simp only [AffineMap.lineMap_apply_module]
      fun_prop
    let H : C(I,C(I,B)) := (⟨F,cf⟩ : C(I × I,B)).curry
    refine ⟨H,?_,?_,fun t => e _ ?_⟩
    · ext x
      simp [H,F]
    · ext x
      simp [H,F]
    constructor <;> simp [H,F,u.1,u.2,j.property.1,j.property.2]
  obtain ⟨L,d,v,z,o⟩ := Exchange.common_path_zero w (c.comp continuous_subtype_val)
    (fun t : C(I,B) × I => t.1 t.2) continuous_eval m (Subtype.val : S → C(I,B)) (e m u) join
  refine ⟨Subtype.val '' L,d.image continuous_subtype_val,
    v.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,z x hx⟩
  intro g cg gp gq gb
  let i : S := ⟨⟨fun x => ⟨g x,gb x⟩,cg.subtype_mk _⟩,gp,gq⟩
  obtain ⟨t,ht⟩ := o i
  exact ⟨t,_,ht,rfl⟩

end SquarePeg.Transport
