import SquarePeg.MirrorLoop

/-! Fully elementary vanishing on disjoint translates and the diagonal identity. -/
noncomputable section
namespace SquarePeg.Mirror.Loop
open Set Real AlignedIncidence
open scoped ComplexConjugate unitInterval

variable {T : Loop} {k : ℝ}

private theorem move {X : Type*} [TopologicalSpace X] {q : X → ℂ} (cq : Continuous q)
    {u : I → ℂ} (cu : Continuous u) (h : ∀ x, q x ∉ range u) :
    Continuous fun x => around u (q x) :=
  change_cont (f := fun z : X × I => u z.2 - q z.1)
    ((cu.comp continuous_snd).sub (cq.comp continuous_fst))
    (fun z => sub_ne_zero.mpr fun e => h z.1 ⟨z.2,e⟩)

theorem Apart.vanish (d : T.Apart k) (p : k ≠ 0) (w : ℂ) (hw : w ∈ T.trace) :
    T.total (w+k) = 0 := by
  let q := fun z : T.trace => z.val + (k:ℂ)
  have c : Continuous q := continuous_subtype_val.add continuous_const
  have au (z) : q z ∉ range T.U := fun h => d _ z.property (.inl h)
  have av (z) : q z ∉ range T.V := fun h => d _ z.property (.inr h)
  have ct : Continuous (fun z => T.total (q z)) := (move c T.cu au).add (move c T.cv av)
  letI := isPreconnected_iff_preconnectedSpace.mp T.connected
  obtain ⟨u,m,b⟩ := T.extremum k p
  suffices e : (fun z => T.total (q z)) = fun _ => 0 from congrFun e ⟨w,hw⟩
  apply (T2Space.isSeparatedMap Circle.exp).eq_of_comp_eq
    isLocalHomeomorph_circleExp.isLocallyInjective ct continuous_const _ ⟨u,m⟩ b
  funext z
  simp only [Function.comp_apply,total,Circle.exp_add,inside_exp T.cu (au z),
    inside_exp T.cv (av z),T.start,T.finish,Circle.exp_zero,div_mul_div_cancel,div_self']

theorem Apart.diagonal (d : T.Apart k) :
    around T.U (T.U 0 - k) + around T.U (T.U 1 + k) = 0 := by
  let f := fun p : I × I => T.U p.1 - (T.U (max p.1 p.2) + k)
  have c : Continuous f := (T.cu.comp continuous_fst).sub
    ((T.cu.comp (continuous_fst.max continuous_snd)).add continuous_const)
  have e (p : I × I) : f p ≠ 0 :=
    sub_ne_zero.mpr fun h => d _ (T.u _) (.inl ⟨p.1,h⟩)
  have b : (fun s => f (s,0)) = fun _ => -(k:ℂ) := by
    funext s
    simp [f,max_eq_left (show (0:I) ≤ s from bot_le)]
  have r : (fun t => f (1,t)) = fun _ => -(k:ℂ) := by
    funext t
    simp [f,max_eq_left (show t ≤ (1:I) from le_top)]
  have l : (fun t => f (0,t)) = fun t => -(T.U t - (T.U 0 - k)) := by
    funext t
    simp only [f,max_eq_right (show (0:I) ≤ t from bot_le)]
    ring
  have a : (fun s => f (s,1)) = fun s => T.U s - (T.U 1 + k) := by
    funext s
    simp only [f,max_eq_right (show s ≤ (1:I) from le_top)]
  have u : Clear (fun t => T.U t - (T.U 0 - k)) := by
    refine ⟨T.cu.sub continuous_const,fun t h => e (0,t) ?_⟩
    have eq := congrFun l t
    simp only [h,neg_zero] at eq
    exact eq
  have h := rectangle c e
  rw [b,r,l,a,change_const,zero_add,u.neg] at h
  exact h.symm

end SquarePeg.Mirror.Loop
