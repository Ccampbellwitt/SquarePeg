import SquarePeg.SupportLabel
import SquarePeg.PlaneCrossing

/-!
# An argument bound from a disjoint slit

Work in coordinates centered at the observer, with the slit in the closed
upper half-plane. An avoiding path cannot pass from below the argument
strip to above it, even if neither curve has a monotone radius. This is
a crossing of compact paths in the real polar cover.
-/

noncomputable section
namespace SquarePeg.PolarSlit
open Mirror AlignedIncidence Set Real
open scoped unitInterval

private theorem radial (z : ℂ) :
    (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

/-- A radial crossing inside a closed semicircle obstructs a full transverse
crossing in any translated strip of the angular cover. -/
theorem polar_crossing {u v : I → ℂ} {θ : I → ℝ} {τ : ℝ}
    (hu : Clear u) (him : ∀ s, 0 ≤ (u s).im)
    (hv : Continuous v) (hθ : Reads v θ) (hτ : Circle.exp τ = 1)
    (hsmall : ∀ s, ‖u 0‖ < ‖v s‖) (hbig : ∀ s, ‖v s‖ < ‖u 1‖)
    {a b : I} (hl : θ a < τ) (hh : τ + π < θ b) :
    ∃ s t, u s = v t := by
  let F : I → ℝ × ℝ := fun s => (‖u s‖, τ + (u s).arg)
  let G : I → ℝ × ℝ := fun t => (‖v t‖, θ t)
  have hf : Continuous F := hu.1.norm.prodMk
    (continuous_const.add (SupportLabel.continuous_arg_comp_of_im_nonneg hu.1 hu.2 him))
  have hg : Continuous G := hv.norm.prodMk hθ.1
  obtain ⟨s,t,h⟩ := Exchange.plane_crossing F G hf hg 0 1 a b hsmall hbig
    (fun s => hl.trans_le (le_add_of_nonneg_right (Complex.arg_nonneg_iff.mpr (him s))))
    (fun s => lt_of_le_of_lt (add_le_add_left (Complex.arg_le_pi (u s)) τ) hh)
  have hrad : ‖u s‖ = ‖v t‖ := congrArg Prod.fst h
  have hang : τ + (u s).arg = θ t := congrArg Prod.snd h
  have hd : bearing (u s) = bearing (v t) := by
    rw [← hθ.2 t, ← hang, Circle.exp_add, hτ, one_mul]
    rfl
  exact ⟨s,t,by simpa only [hrad, hd, radial] using (radial (u s)).symm⟩

/-- A path in the upper half-plane from zero, avoiding zero thereafter,
prolonged by the ray beyond its endpoint. The outer path may meet neither
the slit nor its prolongation. -/
structure Slit (u v : I → ℂ) : Prop where
  cont : Continuous u
  start : u 0 = 0
  clear : ∀ s : I, 0 < s → u s ≠ 0
  upper : ∀ s, 0 ≤ (u s).im
  disjoint : ∀ s t, u s ≠ v t
  ray : ∀ c : ℝ, 1 < c → ∀ t, c • u 1 ≠ v t

private theorem Slit.bracket {u v : I → ℂ} (h : Slit u v) (hv : Continuous v) :
    ∃ w : I → ℂ, Clear w ∧ (∀ s, 0 ≤ (w s).im) ∧
      (∀ s t, w s ≠ v t) ∧ (∀ t, ‖w 0‖ < ‖v t‖) ∧ (∀ t, ‖v t‖ < ‖w 1‖) := by
  obtain ⟨l, -, hl⟩ := isCompact_univ.exists_isMinOn univ_nonempty hv.norm.continuousOn
  obtain ⟨r, -, hr⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.norm.continuousOn
  have hlpos : 0 < ‖v l‖ := norm_pos_iff.mpr (by
    intro he
    exact h.disjoint 0 l (h.start.trans he.symm))
  have hupos : 0 < ‖u 1‖ := norm_pos_iff.mpr (h.clear 1 zero_lt_one)
  let m := min ‖v l‖ ‖u 1‖ / 2
  have hmp : 0 < m := half_pos (lt_min hlpos hupos)
  have hm : m < min ‖v l‖ ‖u 1‖ := half_lt_self (lt_min hlpos hupos)
  obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value
    (mem_univ (0 : I)) (mem_univ (1 : I)) h.cont.norm.continuousOn
    (show m ∈ Icc ‖u 0‖ ‖u 1‖ from
      ⟨by rw [h.start, norm_zero]; exact hmp.le, (lt_min_iff.mp hm).2.le⟩)
  change ‖u q‖ = m at hq
  have hqp : 0 < q := lt_of_le_of_ne (bot_le : (0 : I) ≤ q) (by
    rintro rfl
    rw [h.start, norm_zero] at hq
    exact hmp.ne hq)
  obtain ⟨c, hc⟩ := exists_gt (max 1 (‖v r‖ / ‖u 1‖))
  obtain ⟨hc1, hcr⟩ := max_lt_iff.mp hc
  let f : I → I := fun s => ⟨(1-(s:ℝ)) * (q:ℝ) + (s:ℝ), by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr s.2.2) q.2.1) s.2.1
    · nlinarith [s.2.2, q.2.2]⟩
  have hf : Continuous f := by unfold f; fun_prop
  have hfq (s : I) : q ≤ f s := by
    change (q:ℝ) ≤ (1-(s:ℝ)) * (q:ℝ) + (s:ℝ)
    nlinarith [s.2.1,q.2.2]
  let w₁ : Path (u q) (u 1) := ⟨⟨u ∘ f, h.cont.comp hf⟩,
    by change u (f 0) = _; congr 1; ext; simp [f],
    by change u (f 1) = _; congr 1; ext; simp [f]⟩
  let w := w₁.trans (Path.segment (u 1) (c • u 1))
  have good (s : I) : w s ≠ 0 ∧ 0 ≤ (w s).im ∧ ∀ t, w s ≠ v t := by
    have hs : w s ∈ range w := mem_range_self s
    rw [show range w = _ from Path.trans_range _ _, Path.range_segment] at hs
    rcases hs with ⟨t, ht⟩ | ht
    · rw [← ht]
      exact ⟨h.clear (f t) (hqp.trans_le (hfq t)), h.upper _, h.disjoint _⟩
    · rcases ht with ⟨a,b,ha,hb,hab,he⟩
      rw [smul_smul, ← add_smul] at he
      rw [← he]
      have h1 : 1 ≤ a+b*c := by nlinarith
      have hp : 0 < a+b*c := zero_lt_one.trans_le h1
      refine ⟨smul_ne_zero hp.ne' (h.clear 1 zero_lt_one), ?_, ?_⟩
      · simpa using mul_nonneg hp.le (h.upper 1)
      · rcases h1.eq_or_lt with h1|h1
        · rw [← h1,one_smul]
          exact h.disjoint 1
        · exact h.ray _ h1
  refine ⟨w, ⟨w.continuous, fun s => (good s).1⟩, fun s => (good s).2.1,
    fun s => (good s).2.2, ?_, ?_⟩
  · intro t
    rw [Path.source, hq]
    exact (lt_min_iff.mp hm).1.trans_le (hl (mem_univ t))
  · intro t
    rw [Path.target, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hc1)]
    exact lt_of_le_of_lt (hr (mem_univ t)) ((div_lt_iff₀ hupos).mp hcr)

theorem Slit.no_pass {u v : I → ℂ} {θ : I → ℝ} {τ : ℝ}
    (h : Slit u v) (hv : Continuous v) (hθ : Reads v θ) (hτ : Circle.exp τ = 1)
    {a b : I} (hl : θ a < τ) (hh : τ + π < θ b) : False := by
  obtain ⟨w, hw, him, hd, hl', hh'⟩ := h.bracket hv
  obtain ⟨s,t,hst⟩ := polar_crossing hw him hv hθ hτ hl' hh' hl hh
  exact hd s t hst

/-- If the far end of a disjoint path has lifted argument above the slit,
the lift cannot fall below the slit at the other end. -/
theorem Slit.lower {u v : I → ℂ} {θ : I → ℝ}
    (h : Slit u v) (hv : Continuous v) (hθ : Reads v θ)
    (h₁ : π < θ 1) : 0 ≤ θ 0 := by
  by_contra! h₀
  exact h.no_pass hv hθ Circle.exp_zero h₀ (by simpa using h₁ : 0 + π < θ 1)

/-- The upper estimate uses a translate of the other slit by a full turn. -/
theorem Slit.upper_bound {u v : I → ℂ} {θ : I → ℝ}
    (h : Slit u v) (hv : Continuous v) (hθ : Reads v θ)
    (h₀ : θ 0 < 2 * π) : θ 1 ≤ 3 * π := by
  by_contra! h₁
  exact h.no_pass hv hθ Circle.exp_two_pi h₀ (by linarith : 2 * π + π < θ 1)

/-- Cut the exterior arc at a mark. The lifts before and after the cut match.
The two slits can be different and need only avoid their respective pieces. -/
theorem exterior_lift_bound {L R f g : I → ℂ} {α β : I → ℝ}
    (hl : Slit L f) (hr : Slit R g) (hf : Continuous f) (hg : Continuous g)
    (ha : Reads f α) (hb : Reads g β) (join : α 1 = β 0)
    (h₀ : α 0 ≤ π) (h₁ : 2 * π ≤ β 1) :
    α 1 ∈ Icc 0 (3 * π) := by
  constructor
  · rw [join]
    exact hr.lower hg hb (by linarith [Real.pi_pos])
  · exact hl.upper_bound hf ha (by linarith [Real.pi_pos])

/-- A positive principal angle with a negative integral label would have
increment strictly less than minus pi. -/
theorem label_nonneg {δ φ : ℝ} {k : ℤ} (hd : -π ≤ δ) (hp : φ < π)
    (hk : δ = φ + 2 * π * k) : 0 ≤ k := by
  by_contra! hn
  have hk' : (k : ℝ) ≤ -1 := by
    exact_mod_cast (show k ≤ -1 by omega)
  nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le]

/-- At X the mark supplies the terminal lifted angle. -/
theorem first_label_nonneg {τ θ φ : ℝ} {a : ℤ}
    (ht : 0 ≤ τ) (hθ : θ ≤ π) (hp : φ < π)
    (ha : τ - θ = φ + 2 * π * a) : 0 ≤ a :=
  label_nonneg (by linarith) hp ha

/-- At Z the mark supplies the initial lifted angle. -/
theorem last_label_nonneg {τ θ ψ : ℝ} {b : ℤ}
    (ht : τ ≤ 3 * π) (hθ : 0 ≤ θ) (hq : ψ < π)
    (hb : θ + 2 * π - τ = ψ + 2 * π * b) : 0 ≤ b :=
  label_nonneg (by linarith) hq hb

end SquarePeg.PolarSlit
