import SquarePeg.SupportContacts

/-! A jump of the corner phase forces a simultaneous zero when
the three other sides of a rectangle avoid the cut. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

private theorem rectLift (z : I × I → Circle) (hz : Continuous z) :
    ∃ l : I × I → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = z x := by
  let H := fun p : I × (I × I) => (σ p.1 * p.2.1, σ p.1 * p.2.2)
  have hH : Continuous H := by
    have m (g : I × (I × I) → I) (hg : Continuous g) :
        Continuous (fun p : I × (I × I) => σ p.1 * g p) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst)).mul (continuous_subtype_val.comp hg)
    exact (m _ continuous_snd.fst).prodMk (m _ continuous_snd.snd)
  exact contraction_lift H hH (0,0) (by simp [H]) (by simp [H]) z hz

/-- Avoid the positive real ray and the origin. -/
def Safe (z : ℂ) : Prop := z.re < 0 ∨ z.im ≠ 0

theorem Safe.avoid {z : ℂ} (h : Safe z) : bearing z ≠ Circle.exp 0 := by
  intro e
  have eq : (‖z‖ : ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
  rw [e] at eq
  simp at eq
  have a := congrArg Complex.re eq
  have b := congrArg Complex.im eq
  simp at a b
  rcases h with h | h
  · exact (not_lt.mpr (a ▸ norm_nonneg z)) h
  · exact h b.symm

private theorem correction (z : I × I → Circle) (cz : Continuous z)
    (l : I × I → ℝ) (cl : Continuous l) (el : ∀ x, Circle.exp (l x) = z x)
    (p : I → I × I) (cp : Continuous p) (a : ∀ t, z (p t) ≠ Circle.exp 0) :
    l (p 0) - cut 0 (z (p 0)) = l (p 1) - cut 0 (z (p 1)) := by
  have c := cut_cont (S := univ) (t := fun _ : I => 0) continuousOn_const
    (cz.comp cp).continuousOn (fun t _ => a t)
  exact constant_exp (v := 1) isPreconnected_univ ((cl.comp cp).continuousOn.sub c)
    (fun t _ => by simp only [Function.comp_apply, Circle.exp_sub, el, exp_cut, div_self'])
    (mem_univ 0) (mem_univ 1)

theorem hit (F : I × I → ℂ) (cf : Continuous F)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Safe (F (u,v)))
    (finish : ∀ u : I, Safe (F (u,1))) :
    ∃ u v : I, F (u,v) = 0 := by
  by_contra! no
  let z := fun p => bearing (F p)
  have cz : Continuous z := continuous_bearing cf (fun p => no p.1 p.2)
  obtain ⟨l,cl,el⟩ := rectLift z cz
  have vert (u : I) (h : u = 0 ∨ u = 1) :=
    correction z cz l cl el (fun v => (u,v)) (continuous_const.prodMk continuous_id)
      (fun v => (ends u h v).avoid)
  have top := correction z cz l cl el (fun u => (u,1)) (continuous_id.prodMk continuous_const)
    (fun u => (finish u).avoid)
  have equal := (vert 0 (.inl rfl)).trans (top.trans (vert 1 (.inr rfl)).symm)
  obtain ⟨b,cb,eb,jump⟩ := start
  have bot : Continuous (fun u : I => l (u,0)) := cl.comp (continuous_id.prodMk continuous_const)
  have diff := constant_exp (v := 1) isPreconnected_Icc (cb.sub bot.continuousOn)
    (fun t ht => by rw [Circle.exp_sub, eb t ht, el]; exact div_self' _)
    (left_mem_Icc.mpr (show (0:I) ≤ 1 by exact zero_le_one))
    (right_mem_Icc.mpr (show (0:I) ≤ 1 by exact zero_le_one))
  apply jump
  change b 0 - cut 0 (z (0,0)) = b 1 - cut 0 (z (1,0))
  linarith

end SquarePeg.GapDeformation
