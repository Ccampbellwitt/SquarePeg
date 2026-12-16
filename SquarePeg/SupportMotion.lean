import SquarePeg.SupportCut

/-!
# Keeping one support contact fixed

One endpoint moves on an injective parameter arc and the other
stays fixed. The moving chord never points into the wrong open
half-plane. Equality of the normal projections is allowed.
-/

noncomputable section
namespace SquarePeg.Support
open Set Real Exchange ChordAngle
open scoped unitInterval

theorem avoiding_arc {u v w : Circle} (vu : v ≠ u) (wu : w ≠ u) (vw : v ≠ w) :
    ∃ f : I → Circle, Continuous f ∧ Function.Injective f ∧ f 0 = v ∧ f 1 = w ∧
      ∀ t, f t ≠ u := by
  obtain ⟨a,ha,ea⟩ := positive_arg (div_ne_one.mpr vu)
  obtain ⟨b,hb,eb⟩ := positive_arg (div_ne_one.mpr wu)
  let r := fun t : I => (1-t.val)*a + t.val*b
  have cr : Continuous r := by unfold r; fun_prop
  have hr (t : I) : r t ∈ Ioo 0 (2*π) :=
    convex_Ioo (𝕜 := ℝ) 0 (2*π) ha hb
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have ne : b - a ≠ 0 := by
    intro e
    have he := congrArg Circle.exp (sub_eq_zero.mp e)
    rw [ea,eb] at he
    rw [div_eq_mul_inv,div_eq_mul_inv] at he
    exact vw (mul_right_cancel he.symm)
  refine ⟨fun t => u * Circle.exp (r t),continuous_const.mul (Circle.exp.continuous.comp cr),
    ?_,?_,?_,?_⟩
  · intro x y e
    have eq : Circle.exp (r x) = Circle.exp (r y) := mul_left_cancel e
    have arg : r x = r y := by
      rcases lt_trichotomy (r x) (r y) with lt|h|gt
      · exact (apart lt (by linarith [(hr x).1,(hr y).2]) eq.symm).elim
      · exact h
      exact (apart gt (by linarith [(hr y).1,(hr x).2]) eq).elim
    apply Subtype.ext
    apply mul_right_cancel₀ ne
    unfold r at arg
    linarith
  · simp [r,ea]
  · simp [r,eb]
  · intro t e
    have h : Circle.exp (r t) = 1 := mul_left_cancel (e.trans (mul_one _).symm)
    exact apart (hr t).1 (by linarith [(hr t).2]) (by rw [h,Circle.exp_zero])

variable {γ : Circle → ℂ} {p r : Position}

/-- The two alternatives record the moving endpoint unambiguously. -/
def Motion (γ : Circle → ℂ) (f : I → Position) : Prop :=
  Continuous f ∧ Function.Injective f ∧ (∀ t, f t ∈ Allowed γ) ∧
  (∀ t, (f t).1 = (f 0).1) ∧
  ((∀ t, (f t).2.1 = (f 0).2.1) ∨ ∀ t, (f t).2.2 = (f 0).2.2)

theorem move_support (hγ : Continuous γ) (inj : Function.Injective γ)
    (hp : p ∈ Pivots γ) (hr : r ∈ Pivots γ) (hn : p.1 = r.1)
    (fixed : p.2.1 = r.2.1 ∨ p.2.2 = r.2.2) (diff : p ≠ r) :
    ∃ f : I → Position, Motion γ f ∧ f 0 = p ∧ f 1 = r := by
  have ne := (pivot_allowed hγ inj hp).1
  have ne' := (pivot_allowed hγ inj hr).1
  rcases fixed with l|u
  · have d : p.2.2 ≠ r.2.2 := fun e => diff (Prod.ext hn (Prod.ext l e))
    obtain ⟨a,ca,ia,z,o,avoid⟩ := avoiding_arc ne.symm (l.symm ▸ ne'.symm) d
    refine ⟨fun t => (p.1,p.2.1,a t),⟨continuous_const.prodMk (continuous_const.prodMk ca),
      fun _ _ e => ia (congrArg (fun s : Position => s.2.2) e),?_,fun _ => rfl,
      .inl (fun _ => rfl)⟩,Prod.ext rfl (Prod.ext rfl z),Prod.ext hn (Prod.ext l o)⟩
    intro t
    exact ⟨(avoid t).symm,by dsimp; rw [depth_sub]; exact sub_nonneg.mpr (hp (a t)).1⟩
  · have d : p.2.1 ≠ r.2.1 := fun e => diff (Prod.ext hn (Prod.ext e u))
    obtain ⟨a,ca,ia,z,o,avoid⟩ := avoiding_arc ne (u.symm ▸ ne') d
    refine ⟨fun t => (p.1,a t,p.2.2),⟨continuous_const.prodMk (ca.prodMk continuous_const),
      fun _ _ e => ia (congrArg (fun s : Position => s.2.1) e),?_,fun _ => rfl,
      .inr (fun _ => rfl)⟩,Prod.ext rfl (Prod.ext z rfl),Prod.ext hn (Prod.ext o u)⟩
    intro t
    exact ⟨avoid t,by dsimp; rw [depth_sub]; exact sub_nonneg.mpr (hp (a t)).2⟩

end SquarePeg.Support
