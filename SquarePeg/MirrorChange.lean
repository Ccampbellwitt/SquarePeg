import SquarePeg.EncounterContinuation
import SquarePeg.ExchangeIntersection

/-!
# Continuous changes of argument

All increments are in radians. We need only interval lifts and the
four edges of a rectangle. No isolated zeros are required.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set AlignedIncidence Exchange
open scoped ComplexConjugate unitInterval

def Clear (u : I → ℂ) := Continuous u ∧ ∀ s, u s ≠ 0

def Reads (u : I → ℂ) (l : I → ℝ) :=
  Continuous l ∧ ∀ s, Circle.exp (l s) = bearing (u s)

open Classical in
def change (u : I → ℂ) : ℝ :=
  if h : ∃ l, Reads u l then h.choose 1 - h.choose 0 else 0

variable {u v : I → ℂ}

theorem Reads.eval {l : I → ℝ} (r : Reads u l) :
    change u = l 1 - l 0 := by
  have h : ∃ g, Reads u g := ⟨l,r⟩
  rw [change,dif_pos h]
  have k := h.choose_spec
  have e : (fun s => h.choose s - h.choose 0) = fun s => l s - l 0 := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective (k.1.sub continuous_const)
      (r.1.sub continuous_const) _ 0
    · simp
    funext s
    simp only [Function.comp_apply,Circle.exp_sub,k.2,r.2]
  exact congrFun e 1

theorem Clear.lift (p : Clear u) : ∃ l, Reads u l := by
  let g := fun z : Unit × I => bearing (u z.2) / bearing (u 0)
  have c : Continuous g := ((continuous_bearing p.1 p.2).comp continuous_snd).div' continuous_const
  obtain ⟨l,h,e,_,_⟩ := path_family_lift g c (by simp [g])
  exact ⟨fun s => l () s + Complex.arg (u 0),(h _).add continuous_const,fun s => by
    rw [Circle.exp_add,e]; exact div_mul_cancel _ _⟩

theorem Clear.exp (p : Clear u) :
    Circle.exp (change u) = bearing (u 1) / bearing (u 0) := by
  obtain ⟨l,r⟩ := p.lift
  rw [r.eval,Circle.exp_sub,r.2,r.2]

theorem change_const (a : ℂ) : change (fun _ => a) = 0 :=
  (Reads.eval (l := fun _ => Complex.arg a) ⟨continuous_const,fun _ => rfl⟩).trans (sub_self _)

theorem change_cont {X : Type*} [TopologicalSpace X] {f : X × I → ℂ}
    (c : Continuous f) (e : ∀ z, f z ≠ 0) :
    Continuous fun x => change (fun s => f (x,s)) := by
  let g := fun z : X × I => bearing (f z) / bearing (f (z.1,0))
  have a := continuous_bearing c e
  have b : Continuous g := a.div' (a.comp (continuous_fst.prodMk continuous_const))
  obtain ⟨l,h,w,o,k⟩ := path_family_lift g b (by simp [g])
  apply k.congr
  intro x
  have r : Reads (fun s => f (x,s)) (fun s => l x s + Complex.arg (f (x,0))) := by
    refine ⟨(h _).add continuous_const,fun s => ?_⟩
    rw [Circle.exp_add,w]
    exact div_mul_cancel _ _
  rw [r.eval,o]
  ring


theorem rectangle {f : I × I → ℂ} (c : Continuous f) (e : ∀ z, f z ≠ 0) :
    change (fun s => f (s,0)) + change (fun t => f (1,t)) =
    change (fun t => f (0,t)) + change (fun s => f (s,1)) := by
  let D := fun t => change (fun s => f (s,t))
  have cd : Continuous D := change_cont (f := f ∘ Prod.swap) (c.comp continuous_swap) (fun z => e z.swap)
  have cu (s : I) : Clear (fun t => f (s,t)) :=
    ⟨c.comp (continuous_const.prodMk continuous_id),fun _ => e _⟩
  have cv (t : I) : Clear (fun s => f (s,t)) :=
    ⟨c.comp (continuous_id.prodMk continuous_const),fun _ => e _⟩
  obtain ⟨u,l⟩ := (cu 0).lift
  obtain ⟨v,r⟩ := (cu 1).lift
  have same : (fun t => D t - D 0) = fun t => (v t - v 0) - (u t - u 0) := by
    apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
      isLocalHomeomorph_circleExp.isLocallyInjective (cd.sub continuous_const)
      ((r.1.sub continuous_const).sub (l.1.sub continuous_const)) _ 0
    · simp
    funext t
    simp only [Function.comp_apply,D,Circle.exp_sub,(cv t).exp,(cv 0).exp,l.2,r.2]
    exact div_div_div_comm _ _ _ _
  rw [l.eval,r.eval]
  have k := congrFun same 1
  dsimp only [D] at k
  linarith

end SquarePeg.Mirror
