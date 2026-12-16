import SquarePeg.ExchangeIntersection
import Mathlib.Topology.SeparatedMap

/-!
# Lifting a family of phases normalized along the diagonal

The parameter space need not have paths. Compactness makes the
principal correction work uniformly over each nearby slice.
The last result excludes a nontrivial rotation multiplier under
the map (x,y) ↦ (y,s x) for a phase inverted by transposition.
-/

noncomputable section
namespace SquarePeg.Quarter
open Set RelativePhase

variable {X : Type*} [TopologicalSpace X] [ConnectedSpace X] [CompactSpace X]

private theorem unique {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ y, Circle.exp (f y) = Circle.exp (g y)) (a : Y) (ha : f a = g a) :
    f = g :=
  (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
    isLocalHomeomorph_circleExp.isLocallyInjective hf hg (funext he) a ha

/-- Liftability on each slice gives a continuous joint lift when
the value on the diagonal is fixed to one. -/
theorem joint_lift (F : X × X → Circle) (hf : Continuous F)
    (diag : ∀ x, F (x,x) = 1)
    (lifts : ∀ x, ¬ Essential {x} (fun y => F (x,y))) :
    ∃ L : X × X → ℝ, Continuous L ∧
      (∀ p, Circle.exp (L p) = F p) ∧ ∀ x, L (x,x) = 0 := by
  unfold Essential at lifts
  choose l hl he hz using fun x => not_not.mp (lifts x)
  refine ⟨fun p => l p.1 p.2,?_,fun p => he _ _,fun x => hz _ x rfl⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  let Q := fun p : X × X => F p / F (x,p.2)
  have hQ : Continuous Q := hf.div' (hf.comp (continuous_const.prodMk continuous_snd))
  let V := {p : X × X | (Q p : ℂ) ∈ Complex.slitPlane}
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hQ)
  have sub : ({x} : Set X) ×ˢ (univ : Set X) ⊆ V := by
    rintro ⟨a,b⟩ ⟨ha,_⟩
    have h : a = x := ha
    subst a
    change (↑(F (x,b) / F (x,b)) : ℂ) ∈ Complex.slitPlane
    rw [div_self',Circle.coe_one]
    exact Complex.one_mem_slitPlane
  obtain ⟨U,W,op,_,hx,full,box⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hV sub
  have all (a) (ha : a ∈ U) (b) : (a,b) ∈ V :=
    box (show (a,b) ∈ U ×ˢ W from ⟨ha,full (mem_univ _)⟩)
  let g := fun p : X × X => Complex.arg (Q p : ℂ) + l x p.2
  have cont (p : X × X) (hp : p ∈ V) : ContinuousAt g p := by
    exact (ContinuousAt.comp' (f := fun a => (Q a : ℂ)) (x := p)
      (Complex.continuousAt_arg hp) (continuous_subtype_val.comp hQ).continuousAt).add
      ((hl x).comp continuous_snd).continuousAt
  have arg (p : X × X) : Circle.exp (g p) = F p := by
    unfold g Q
    rw [Circle.exp_add,Circle.exp_arg,he,div_mul_cancel]
  have base := hx (mem_singleton x)
  apply ((cont (x,y) (all x base y)).sub
    (ContinuousAt.comp' (f := fun p : X × X => (p.1,p.1)) (x := (x,y))
      (cont (x,x) (all x base x)) (continuous_fst.prodMk continuous_fst).continuousAt)).congr
  have near : ∀ᶠ p : X × X in nhds (x,y), p.1 ∈ U :=
    (op.preimage continuous_fst).eventually_mem base
  apply near.mono
  rintro ⟨a,b⟩ ha
  have cl : Continuous (fun z => g (a,z)) := continuous_iff_continuousAt.mpr fun z =>
    (cont (a,z) (all a ha z)).comp (continuous_const.prodMk continuous_id).continuousAt
  have eq : (fun z => g (a,z) - g (a,a)) = l a := by
    apply unique (cl.sub continuous_const) (hl a) _ a (by simp [hz a a rfl])
    intro z
    rw [Circle.exp_sub,arg,arg,diag,he,div_one]
  exact congrFun eq b

private theorem half_lift {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]
    (F : Y → Circle) (hf : Continuous F) (L : Y → ℝ) (hl : Continuous L)
    (he : ∀ p, Circle.exp (L p) = F p ^ 2)
    (a : Y) (ha : F a = 1) (za : L a = 0) :
    ∀ p, Circle.exp (L p / 2) = F p := by
  let D := fun p => (↑(Circle.exp (L p / 2) / F p) : ℂ)
  have hd : Continuous D :=
    continuous_subtype_val.comp ((Circle.exp.continuous.comp (hl.div_const 2)).div' hf)
  have pair (p : Y) : D p = 1 ∨ D p = -1 := by
    apply sq_eq_one_iff.mp
    unfold D
    rw [sq,← Circle.coe_mul,div_mul_div_comm,← Circle.exp_add,add_halves,he,sq,div_self',
      Circle.coe_one]
  have both : {p | D p = 1}ᶜ = {p | D p = -1} := by
    ext p
    change D p ≠ 1 ↔ D p = -1
    exact ⟨(pair p).resolve_left,fun h => by rw [h]; norm_num⟩
  have hc : IsClopen {p | D p = 1} := by
    refine ⟨isClosed_eq hd continuous_const,isClosed_compl_iff.mp ?_⟩
    rw [both]
    exact isClosed_eq hd continuous_const
  have mem : a ∈ {p | D p = 1} := by simp [D,za,ha]
  intro p
  apply div_eq_one.mp
  apply Circle.ext
  rw [Circle.coe_one]
  exact (show p ∈ {p | D p = 1} from hc.eq_univ ⟨a,mem⟩ ▸ mem_univ p)

/-- A transposition-inverted phase cannot acquire a nontrivial
constant multiplier under the quarter-step. -/
theorem multiplier_one (s : X → X) (hs : Continuous s) (hi : Function.Involutive s)
    (H : X × X → Circle) (hh : Continuous H) (diag : ∀ x, H (x,x) = 1)
    (rev : ∀ x y, H (y,x) = (H (x,y))⁻¹)
    (c : Circle) (step : ∀ x y, H (y,s x) = c * H (x,y)) : c = 1 := by
  have lifts (x : X) : ¬ Essential {x} (fun y => H (x,y)^2) := by
    let G := fun p : X × X => H (x,p.2) / H p * H (p.1,x)
    have hg : Continuous G := ((hh.comp (continuous_const.prodMk continuous_snd)).div' hh).mul
      (hh.comp (continuous_fst.prodMk continuous_const))
    intro bad
    have no : Essential {x} (fun _ => (1:Circle)) := by
      apply essential_homotopy bad G hg (s x) x
      · intro y
        change H (x,y) / H (s x,y) * H (s x,x) = _
        rw [rev y (s x),rev x (s x),step,step,diag,mul_one,div_inv_eq_mul,
          mul_assoc, mul_comm c, mul_assoc _ c, mul_inv_cancel, mul_one, sq]
      · intro y
        simp [G,diag]
      · rintro a z rfl'
        have eq : z = x := rfl'
        subst z
        simp [G,diag]
    exact no ⟨fun _ => 0,continuous_const,fun _ => Circle.exp_zero,fun _ _ => rfl⟩
  obtain ⟨L,hl,expL,zl⟩ := joint_lift (fun p => H p ^ 2) (hh.pow 2)
    (by intro x; simp [diag]) lifts
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have arg := half_lift H hh L hl expL (a,a) (diag a) (zl a)
  have inv : (fun p : X × X => L (p.2,p.1)) = (fun p => -L p) := by
    apply unique (hl.comp continuous_swap) hl.neg _ (a,a) (by simp [zl])
    rintro ⟨x,y⟩
    change Circle.exp (L (y,x)) = Circle.exp (-L (x,y))
    rw [Circle.exp_neg,expL,expL,rev,inv_pow]
  obtain ⟨x,hx⟩ := Exchange.equalize s hs hi (hl.comp (continuous_id.prodMk hs))
  have same : L (s x,x) = L (x,s x) := by simpa only [Function.comp_apply,id_eq,hi x] using hx
  have opp : L (s x,x) = -L (x,s x) := congrFun inv (x,s x)
  have z : L (x,s x) = 0 := by linarith
  have e := arg (x,s x)
  rw [z,zero_div,Circle.exp_zero,step,diag,mul_one] at e
  exact e.symm

end SquarePeg.Quarter
