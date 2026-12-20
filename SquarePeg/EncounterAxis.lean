import SquarePeg.EncounterAngles

/-! Three strict radial intervals over the same ordered encounter relation. -/
noncomputable section
namespace SquarePeg.Encounter.Readings
open Real Set AlignedIncidence
open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {t : X → I} {z w : X → ℂ}
    (l : Readings t z w)

private theorem proportional {p q v : ℂ} (p0 : p ≠ 0) (q0 : q ≠ 0) (v0 : v ≠ 0)
    (e : bearing p = bearing q * bearing v) :
    ∃ r : ℝ, 0 < r ∧ p = (r:ℂ) * (q*v) := by
  have rad (a : ℂ) : (‖a‖ : ℂ) * (bearing a : ℂ) = a :=
    Complex.norm_mul_exp_arg_mul_I _
  have h := rad p
  rw [e,Circle.coe_mul] at h
  refine ⟨‖p‖/(‖q‖*‖v‖),by positivity,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_mul]
  calc
    p = (‖p‖:ℂ) * ((bearing q:ℂ)*(bearing v:ℂ)) := h.symm
    _ = (‖p‖:ℂ) / ((‖q‖:ℂ)*(‖v‖:ℂ)) *
        (((‖q‖:ℂ)*(bearing q:ℂ))*((‖v‖:ℂ)*(bearing v:ℂ))) := by
      have nq := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr q0)
      have nv := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr v0)
      field_simp
      ring
    _ = _ := by rw [rad,rad]

theorem between (x) (h : l.b x = l.a x + l.c x) :
    ∃ u : ℝ, 1/2 < u ∧ u < 1 ∧ z x = u := by
  obtain ⟨r,hr,e⟩ := proportional (sub_ne_zero.mpr (l.miss x).1) (l.nz x).1
    (sub_ne_zero.mpr (l.miss x).2) (by rw [← l.lb,← l.la,← l.lc,h,mul_add,Circle.exp_add])
  rw [mul_sub,l.pair,mul_one] at e
  have a : 0 < 1+r := by positivity
  refine ⟨(1+r/2)/(1+r),(lt_div_iff₀ a).mpr (by linarith),
    (div_lt_iff₀ a).mpr (by linarith),?_⟩
  push_cast
  apply (eq_div_iff (show (1:ℂ)+r ≠ 0 by exact_mod_cast a.ne')).mpr
  linear_combination e

theorem inner (x) (h : l.c x = 0) :
    ∃ u : ℝ, 0 < u ∧ u < 1/2 ∧ z x = u := by
  obtain ⟨v,hv,e,_⟩ := l.reverse_outer x (n := 0) (by simpa using h)
  have pos : 0 < v := by linarith
  refine ⟨(1/2)/v,by positivity,(div_lt_iff₀ pos).mpr (by linarith),?_⟩
  push_cast
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr pos.ne')).mpr
  rw [← e,l.pair]

include l in
/-- Distinct values, on three possibly different parents. -/
theorem three (d : Spans t) (j : Fin 3) :
    ∃ x, 0 < t x ∧ t x < 1 ∧ ∃ u : ℝ, z x = u ∧
      (if j = 0 then 0 < u ∧ u < 1/2 else if j = 1 then 1/2 < u ∧ u < 1 else 1 < u) := by
  by_cases h : j = 0
  · obtain ⟨x,a,b,c⟩ := d.zero l.cc.neg
      (fun y hy => by rw [(l.lo y hy).2.2]; norm_num)
      (fun y hy => by rw [(l.hi y hy).2.2]; norm_num)
    obtain ⟨u,k,m,e⟩ := l.inner x (neg_eq_zero.mp c)
    exact ⟨x,a,b,u,e,by rw [if_pos h]; exact ⟨k,m⟩⟩
  by_cases k : j = 1
  · obtain ⟨x,a,b,c⟩ := d.zero (l.cb.sub (l.ca.add l.cc))
      (fun y hy => by obtain ⟨e,f,g⟩ := l.lo y hy; simp [e,f,g]; norm_num)
      (fun y hy => by obtain ⟨e,f,g⟩ := l.hi y hy; simp [e,f,g]; norm_num)
    obtain ⟨u,r,s,e⟩ := l.between x (sub_eq_zero.mp c)
    exact ⟨x,a,b,u,e,by rw [if_neg h,if_pos k]; exact ⟨r,s⟩⟩
  obtain ⟨x,a,b,c⟩ := d.zero l.cb
    (fun y hy => by rw [(l.lo y hy).2.1]; norm_num)
    (fun y hy => by rw [(l.hi y hy).2.1]; norm_num)
  obtain ⟨u,r,e,_⟩ := l.outer x (n := 0) (by simpa using c)
  exact ⟨x,a,b,u,e,by simp [h,k,r]⟩

end SquarePeg.Encounter.Readings
