import SquarePeg.SupportWinding

/-! A relative winding obstruction forces a hit on every open ray. -/

namespace SquarePeg.Exchange

open AlignedIncidence
open scoped unitInterval

private theorem cut_cont {F : I → Circle} (hc : Continuous F)
    (u : Circle) (hu : ∀ s, F s ≠ u) :
    Continuous (fun s => Complex.arg ((F s * (Circle.exp Real.pi / u) : Circle) : ℂ)) := by
  let c := Circle.exp Real.pi / u
  have hval : Continuous (fun v : Circle => (v : ℂ)) := continuous_subtype_val
  have h := hval.comp (hc.mul (continuous_const (y := c)))
  apply continuous_iff_continuousAt.mpr
  intro s
  apply ContinuousAt.comp' (f := fun z => ((F z * c : Circle) : ℂ)) (x := s)
    (Complex.continuousAt_arg _) h.continuousAt
  apply Complex.mem_slitPlane_iff_arg.mpr
  refine ⟨?_, Circle.coe_ne_zero _⟩
  intro harg
  have eq := Circle.exp_arg (F s * c)
  rw [harg] at eq
  apply hu s
  apply mul_right_cancel (b := c)
  rw [← eq]
  dsimp [c]
  rw [mul_comm, div_mul_cancel]

private theorem radial_hit {z v : ℂ} (hz : z ≠ 0) (hv : v ≠ 0)
    (h : bearing z = bearing v) :
    ∃ r : ℝ, 0 < r ∧ z = (r : ℂ) * v := by
  refine ⟨‖z‖ / ‖v‖, div_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hv), ?_⟩
  have rad (w : ℂ) : (‖w‖ : ℂ) * (bearing w : ℂ) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))]
  calc
    z * (‖v‖ : ℂ) = ((‖z‖ : ℂ) * (bearing z : ℂ)) * (‖v‖ : ℂ) := by rw [rad]
    _ = (‖z‖ : ℂ) * v := by rw [h, mul_assoc, mul_comm (bearing v : ℂ), rad]

/-- If the arcs have different turns around X, one hits the open ray in direction v. -/
theorem arcTurn_ray {f g : I → ℂ} {X v : ℂ}
    (hf : Continuous f) (hg : Continuous g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (nf : ∀ s, f s ≠ X) (ng : ∀ s, g s ≠ X) (ht : ArcTurn f g X) (hv : v ≠ 0) :
    ∃ s : I, ∃ r : ℝ, 0 < r ∧ (f s = X + r * v ∨ g s = X + r * v) := by
  by_contra hn
  have avoid (a : I → ℂ) (na : ∀ s, a s ≠ X) (ha : a = f ∨ a = g)
      (s : I) : bearing (a s - X) ≠ bearing v := by
    intro he
    obtain ⟨r, hr, eq⟩ := radial_hit (sub_ne_zero.mpr (na s)) hv he
    have eq' := (sub_eq_iff_eq_add'.mp eq)
    apply hn
    refine ⟨s, r, hr, ?_⟩
    rcases ha with rfl | rfl
    · exact Or.inl eq'
    · exact Or.inr eq'
  let c := Circle.exp Real.pi / bearing v
  let l := fun z : ℂ => Complex.arg ((bearing (z - X) * c : Circle) : ℂ)
  have cont (a : I → ℂ) (ha : Continuous a) (na : ∀ s, a s ≠ X) (h : a = f ∨ a = g) :
      Continuous (fun s => l (a s)) :=
    cut_cont (continuous_bearing (ha.sub continuous_const) (fun s => sub_ne_zero.mpr (na s)))
      (bearing v) (avoid a na h)
  apply ht
  refine ⟨fun s => l (f s) - l (g s),
    (cont f hf nf (.inl rfl)).sub (cont g hg ng (.inr rfl)), ?_, ?_⟩
  · intro s
    unfold l
    rw [Circle.exp_sub, Circle.exp_arg, Circle.exp_arg, mul_div_mul_right_eq_div]
  · intro s hs
    change l (f s) - l (g s) = 0
    rcases hs with rfl | h
    · rw [h0, sub_self]
    · rw [show s = 1 from h, h1, sub_self]

/-- A real comparison path misses the continuation of 0X past X. -/
theorem arcTurn_escape_real {f g : I → ℂ} {X : ℂ}
    (hf : Continuous f) (hg : Continuous g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (nf : ∀ s, f s ≠ X) (hx : 0 < X.im) (ht : ArcTurn f g X)
    (real_g : ∀ s, (g s).im = 0) :
    ∃ s : I, ∃ r : ℝ, 1 < r ∧ f s = r * X := by
  have ng (s : I) : g s ≠ X := by
    intro h
    rw [← h, real_g] at hx
    exact lt_irrefl _ hx
  have hn : X ≠ 0 := by
    intro h
    simp [h] at hx
  obtain ⟨s,r,hr,h⟩ := arcTurn_ray hf hg h0 h1 nf ng ht hn
  rcases h with h | h
  · exact ⟨s, 1+r, by linarith, by rw [h]; push_cast; ring⟩
  · have hi := congrArg Complex.im h
    rw [Complex.add_im, real_g] at hi
    simp at hi
    nlinarith

/-- The chord between 0 and 1 cannot hit the continuation of 0X past X. -/
theorem arcTurn_escape {f : I → ℂ} {X : ℂ}
    (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (nf : ∀ s, f s ≠ X) (hx : 0 < X.im) (ht : ArcTurn f (mix 0 1) X) :
    ∃ s : I, ∃ r : ℝ, 1 < r ∧ f s = r * X := by
  have eq (s : I) : mix 0 1 s = (s.val : ℂ) := by simp [mix]
  have hg : Continuous (mix 0 1) := by
    rw [funext eq]
    exact Complex.continuous_ofReal.comp continuous_subtype_val
  exact arcTurn_escape_real hf hg (by simp [eq,h0]) (by simp [eq,h1]) nf hx ht
    (fun s => by rw [eq, Complex.ofReal_im])

/-- The same escape for the positive complementary arc from B to A. -/
theorem arcTurn_escape_rev {f : I → ℂ} {X : ℂ}
    (hf : Continuous f) (h0 : f 0 = 1) (h1 : f 1 = 0)
    (nf : ∀ s, f s ≠ X) (hx : 0 < X.im) (ht : ArcTurn f (mix 1 0) X) :
    ∃ s : I, ∃ r : ℝ, 1 < r ∧ f s = r * X := by
  have eq (s : I) : mix 1 0 s = ((1 - s.val : ℝ) : ℂ) := by simp [mix]
  have hg : Continuous (mix 1 0) := by
    rw [funext eq]
    exact Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)
  exact arcTurn_escape_real hf hg (by simp [eq,h0]) (by simp [eq,h1]) nf hx ht
    (fun s => by rw [eq, Complex.ofReal_im])

end SquarePeg.Exchange
