import SquarePeg.MirrorVector
import SquarePeg.RectangleDiagonal

/-!
# Support winding labels vanish; the obtuse-wall short-leg case

This formalizes the winding-label side of one trichotomy case from
PR #321 (`docs/opposite-ray-wall-trichotomy.md`): at the `θ → π` wall
of the conditional obtuse parallelogram release
(`docs/actual-support-obtuse-shape.md`, PR #320), the short-leg case
`t < 1` puts the fourth vertex `Y` between the support vertex `P` and
`R`, on the supporting line.  The paper excludes this configuration
with the genuine nonzero label `r`: the actual arc `Z → P` together
with the closing chord `P Z` is a loop avoiding `Y` and contained in
the supporting half-plane, whose boundary line passes through `Y`,
so its winding about `Y` must vanish, contradicting `r ≠ 0`.

What is proved here is exactly that support winding obstruction, in
the repository's argument-change language (`Mirror.change`):

* `change_eq_zero_of_im_nonneg_loop`: a loop avoiding the origin and
  contained in the closed upper half-plane has argument change `0`.
  The lift is `Complex.arg` itself, continuous within the upper
  half-plane even across the negative real axis.
* `change_eq_zero_of_halfplane_loop`: the same for any closed
  half-plane through the origin, by rotation.
* `support_label_eq_zero`: a loop avoiding an observer `Y` and
  contained in a closed half-plane whose boundary line passes
  through `Y` has winding label `0` about `Y`.
* `obtuse_wall_label_eq_zero` and
  `obtuse_wall_short_leg_no_nonzero_label`: at the opposite-ray wall
  `v = -t • u`, `t > 0`, support on both legs forces `Y = P + u + v`
  onto the supporting line (the `opposite_ray_support_vanishes`
  geometry of PR #321), so any loop in the supporting half-plane
  avoiding `Y` — in particular the arc-plus-chord loop carrying the
  label `r` in the `t < 1` case — has label `0` about `Y`.  A
  genuine nonzero label therefore excludes the short-leg wall case.

Sharpness (`change_exp_loop`): without the half-plane hypothesis a
loop can have argument change `2π`, so the support hypothesis is
doing the work; this is the same escape the acute wall exhibits
geometrically (`same_ray_sum_norm_gt`).

What is *not* proved: that the actual arc-plus-chord loop of the
paper satisfies the loop hypotheses (continuity, avoidance of `Y`,
containment in the supporting half-plane) for a genuine rectangle
family, that the label `r` is constructed and nonzero, or any part
of the degree argument.  The genuine labels remain paper-level
input, consumed here as the explicit hypothesis `change ≠ 0`.
C4/ROOT and the unrestricted conjecture remain open.
-/

noncomputable section
namespace SquarePeg.SupportLabel
open Mirror AlignedIncidence
open scoped unitInterval

/-- `Complex.arg` composed with a path in the closed upper half-plane
avoiding the origin is continuous: `arg` is continuous within the
upper half-plane, including at negative real points, where the
one-sided limit is `π`. -/
theorem continuous_arg_comp_of_im_nonneg {u : I → ℂ}
    (hu : Continuous u) (hne : ∀ s, u s ≠ 0)
    (him : ∀ s, 0 ≤ (u s).im) :
    Continuous fun s => Complex.arg (u s) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  have hwithin : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} (u s) := by
    by_cases hneg : (u s).re < 0 ∧ (u s).im = 0
    · exact Complex.continuousWithinAt_arg_of_re_neg_of_im_zero hneg.1 hneg.2
    · have hmem : u s ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hre : 0 < (u s).re
        · exact Or.inl hre
        · right
          intro him0
          apply hneg
          constructor
          · rcases lt_trichotomy (u s).re 0 with h | h | h
            · exact h
            · exfalso
              apply hne s
              exact Complex.ext h him0
            · exact absurd h hre
          · exact him0
      exact (Complex.continuousAt_arg hmem).continuousWithinAt
  have hcomp : ContinuousWithinAt (Complex.arg ∘ u) Set.univ s :=
    hwithin.comp hu.continuousWithinAt (fun t _ => him t)
  exact (continuousWithinAt_univ _ _).mp hcomp

/-- A loop avoiding the origin and contained in the closed upper
half-plane has argument change zero: `arg` itself is a continuous
lift with values in `[0, π]`, and the endpoints agree. -/
theorem change_eq_zero_of_im_nonneg_loop {u : I → ℂ}
    (hu : Clear u) (hloop : u 1 = u 0)
    (him : ∀ s, 0 ≤ (u s).im) :
    change u = 0 := by
  have hreads : Reads u (fun s => Complex.arg (u s)) :=
    ⟨continuous_arg_comp_of_im_nonneg hu.1 hu.2 him, fun s => rfl⟩
  rw [hreads.eval, hloop, sub_self]

/-- Rotating a clear path by a nonzero constant does not change its
argument change. -/
theorem change_mul_const {e : ℂ} (he : e ≠ 0) {u : I → ℂ}
    (hu : Clear u) :
    change (fun s => e * u s) = change u := by
  obtain ⟨l, r⟩ := hu.lift
  have hreads : Reads (fun s => e * u s)
      (fun s => Complex.arg e + l s) := by
    refine ⟨continuous_const.add r.1, fun s => ?_⟩
    rw [Circle.exp_add, r.2]
    show bearing e * bearing (u s) = bearing (e * u s)
    rw [bearing_mul he (hu.2 s)]
  rw [hreads.eval, r.eval]
  ring

/-- A loop avoiding the origin and contained in a closed half-plane
whose boundary line passes through the origin has argument change
zero.  The half-plane is `{z | 0 ≤ (e * z).im}` for a nonzero
rotation `e`. -/
theorem change_eq_zero_of_halfplane_loop {e : ℂ} (he : e ≠ 0)
    {u : I → ℂ} (hu : Clear u) (hloop : u 1 = u 0)
    (hhalf : ∀ s, 0 ≤ (e * u s).im) :
    change u = 0 := by
  have hclear : Clear (fun s => e * u s) :=
    ⟨continuous_const.mul hu.1, fun s => mul_ne_zero he (hu.2 s)⟩
  have hloop' : (fun s => e * u s) 1 = (fun s => e * u s) 0 := by
    simp only [hloop]
  rw [← change_mul_const he hu]
  exact change_eq_zero_of_im_nonneg_loop hclear hloop' hhalf

/-- Support winding obstruction: a loop avoiding the observer `Y`
and contained in a closed half-plane whose boundary line passes
through `Y` has winding label zero about `Y`.  In particular no
genuine nonzero label can be carried by such a loop. -/
theorem support_label_eq_zero {e Y : ℂ} (he : e ≠ 0)
    {w : I → ℂ} (hw : Continuous w) (hloop : w 1 = w 0)
    (havoid : ∀ s, w s ≠ Y)
    (hhalf : ∀ s, 0 ≤ (e * (w s - Y)).im) :
    change (fun s => w s - Y) = 0 := by
  apply change_eq_zero_of_halfplane_loop he _ _ hhalf
  · exact ⟨hw.sub continuous_const,
      fun s => sub_ne_zero.mpr (havoid s)⟩
  · simp only [hloop]

/-- At the opposite-ray wall `v = -(t : ℂ) * u`, `t > 0`, if both
legs lie in the supporting half-plane `{z | 0 ≤ (e * z).im}` through
the support vertex `P`, then the fourth vertex `Y = P + u + v` lies
on the supporting line, and every loop in the supporting half-plane
avoiding `Y` has winding label zero about `Y`. -/
theorem obtuse_wall_label_eq_zero {e P u v : ℂ} {t : ℝ}
    (he : e ≠ 0) (ht : 0 < t) (hv : v = -(t : ℂ) * u)
    (hu : 0 ≤ (e * u).im) (hvv : 0 ≤ (e * v).im)
    {w : I → ℂ} (hw : Continuous w) (hloop : w 1 = w 0)
    (havoid : ∀ s, w s ≠ P + u + v)
    (hhalf : ∀ s, 0 ≤ (e * (w s - P)).im) :
    change (fun s => w s - (P + u + v)) = 0 := by
  have hscale : (e * v).im = -t * (e * u).im := by
    rw [hv]
    have h : e * (-(t : ℂ) * u) = -(t : ℂ) * (e * u) := by ring
    rw [h]
    simp [Complex.neg_re, Complex.neg_im, Complex.mul_im]
  have hu0 : (e * u).im = 0 := by
    by_contra hne
    have hpos : 0 < (e * u).im := lt_of_le_of_ne hu (Ne.symm hne)
    rw [hscale] at hvv
    have : -t * (e * u).im < 0 := by
      apply mul_neg_of_neg_of_pos _ hpos
      linarith
    linarith
  have hY : (e * (u + v)).im = 0 := by
    rw [mul_add, Complex.add_im, hu0]
    have hv0 : (e * v).im = 0 := by rw [hscale, hu0]; simp
    rw [hv0, add_zero]
  apply support_label_eq_zero he hw hloop havoid
  intro s
  have hdecomp : w s - (P + u + v) = (w s - P) - (u + v) := by ring
  rw [hdecomp, mul_sub, Complex.sub_im, hY, sub_zero]
  exact hhalf s

/-- The short-leg trichotomy case `t < 1` — `Y` strictly between
`P` and `R = P + u` — cannot carry a genuine nonzero winding label
about `Y` on any loop in the supporting half-plane avoiding `Y`.
This is the label-`r` exclusion of the paper argument, with the
label consumed as the explicit hypothesis `change ≠ 0`. -/
theorem obtuse_wall_short_leg_no_nonzero_label {e P u v : ℂ} {t : ℝ}
    (he : e ≠ 0) (ht : 0 < t) (_h1 : t < 1) (hv : v = -(t : ℂ) * u)
    (hu : 0 ≤ (e * u).im) (hvv : 0 ≤ (e * v).im)
    {w : I → ℂ} (hw : Continuous w) (hloop : w 1 = w 0)
    (havoid : ∀ s, w s ≠ P + u + v)
    (hhalf : ∀ s, 0 ≤ (e * (w s - P)).im)
    (hlabel : change (fun s => w s - (P + u + v)) ≠ 0) :
    False :=
  hlabel (obtuse_wall_label_eq_zero he ht hv hu hvv hw hloop havoid hhalf)

/-- Sharpness: without a half-plane hypothesis, a loop avoiding the
origin can have argument change `2π`.  The support hypothesis in
the theorems above is essential. -/
theorem change_exp_loop :
    change (fun s : I => (Circle.exp (2 * Real.pi * s) : ℂ)) =
      2 * Real.pi := by
  have hbearing : ∀ θ : ℝ, bearing (Circle.exp θ : ℂ) = Circle.exp θ := by
    intro θ
    apply Subtype.ext
    have h := Complex.norm_mul_exp_arg_mul_I (Circle.exp θ : ℂ)
    rw [show ‖(Circle.exp θ : ℂ)‖ = 1 by simp] at h
    simp only [Complex.ofReal_one, one_mul] at h
    show (bearing (Circle.exp θ : ℂ) : ℂ) = (Circle.exp θ : ℂ)
    unfold bearing
    rw [Circle.coe_exp]
    exact h
  have hreads : Reads (fun s : I => (Circle.exp (2 * Real.pi * s) : ℂ))
      (fun s : I => 2 * Real.pi * s) := by
    refine ⟨continuous_const.mul continuous_subtype_val, fun s => ?_⟩
    rw [hbearing]
  rw [hreads.eval]
  simp

/-- The long-leg trichotomy case `t > 1` — `P` strictly between
`Y = P + u + v` and `R = P + u` — cannot carry a genuine nonzero
winding label about `Y` on any loop in the supporting half-plane
avoiding `Y`.  This is the label-`p` exclusion of the paper
argument (the actual `P → R` arc plus chord `RP` missing `Y`),
with the label consumed as the explicit hypothesis `change ≠ 0`.
The obstruction is the same half-plane fact as the short-leg case:
`obtuse_wall_label_eq_zero` never used `t < 1`. -/
theorem obtuse_wall_long_leg_no_nonzero_label {e P u v : ℂ} {t : ℝ}
    (he : e ≠ 0) (ht : 0 < t) (_h1 : 1 < t) (hv : v = -(t : ℂ) * u)
    (hu : 0 ≤ (e * u).im) (hvv : 0 ≤ (e * v).im)
    {w : I → ℂ} (hw : Continuous w) (hloop : w 1 = w 0)
    (havoid : ∀ s, w s ≠ P + u + v)
    (hhalf : ∀ s, 0 ≤ (e * (w s - P)).im)
    (hlabel : change (fun s => w s - (P + u + v)) ≠ 0) :
    False :=
  hlabel (obtuse_wall_label_eq_zero he ht hv hu hvv hw hloop havoid hhalf)

/-- Equal-leg wall case `t = 1`: the fourth vertex collides with
the support vertex, `Y = P`.  No support or label hypothesis is
needed; this is pure parallelogram algebra. -/
theorem obtuse_wall_equal_leg_collapse {P u v : ℂ}
    (hv : v = -u) : P + u + v = P := by
  rw [hv]; ring

/-- Equal-leg wall case excluded by vertex distinctness alone:
a genuine configuration with `Y ≠ P` cannot sit at `t = 1`. -/
theorem obtuse_wall_equal_leg_no_distinct {P u v : ℂ}
    (hv : v = -u) (hdist : P + u + v ≠ P) : False :=
  hdist (obtuse_wall_equal_leg_collapse hv)

/-- Equal-leg wall case as a parameter collision: if `γ` is an
injective parametrization (Jordan curve) with `γ a = P` and
`γ b = Y = P + u + v` at distinct parameters `a ≠ b`, the
equal-leg wall `v = -u` is impossible, since it forces
`γ b = γ a`.  This packages the endpoint-collision core of the
paper's cyclic-collision argument; the limiting statement that
one complementary arc must shrink as `t → 1` along a family
remains paper-level. -/
theorem obtuse_wall_equal_leg_no_injective_params
    {γ : ℝ → ℂ} (hγ : Function.Injective γ) {a b : ℝ} (hab : a ≠ b)
    {P u v : ℂ} (ha : γ a = P) (hb : γ b = P + u + v)
    (hv : v = -u) : False := by
  apply hab
  apply hγ
  rw [ha, hb, obtuse_wall_equal_leg_collapse hv]

/-- Full obtuse-wall exclusion, modulo the explicit label/loop
hypotheses: at the opposite-ray wall `v = -(t : ℂ) * u`, `t > 0`,
with support on both legs, no loop in the supporting half-plane
avoiding `Y = P + u + v` carries a nonzero winding label about
`Y` — in all three trichotomy cases `t < 1`, `t = 1`, `t > 1`.
In particular a genuine nonzero label `p` or `r` (paper input)
excludes the whole `θ = π` wall, with no case split needed. -/
theorem obtuse_wall_no_nonzero_label {e P u v : ℂ} {t : ℝ}
    (he : e ≠ 0) (ht : 0 < t) (hv : v = -(t : ℂ) * u)
    (hu : 0 ≤ (e * u).im) (hvv : 0 ≤ (e * v).im)
    {w : I → ℂ} (hw : Continuous w) (hloop : w 1 = w 0)
    (havoid : ∀ s, w s ≠ P + u + v)
    (hhalf : ∀ s, 0 ≤ (e * (w s - P)).im)
    (hlabel : change (fun s => w s - (P + u + v)) ≠ 0) :
    False :=
  hlabel (obtuse_wall_label_eq_zero he ht hv hu hvv hw hloop havoid hhalf)

/-- Wall exclusion with the two paper routes kept separate: the
unequal cases `t ≠ 1` are excluded by a genuine nonzero label on
a supporting-half-plane loop avoiding `Y`, and the equal case
`t = 1` is excluded by vertex distinctness `Y ≠ P` alone, with
no label or support hypothesis needed there.  Either route
closes its case; together they exclude the whole wall. -/
theorem obtuse_wall_excluded {e P u v : ℂ} {t : ℝ}
    (he : e ≠ 0) (ht : 0 < t) (hv : v = -(t : ℂ) * u)
    (hu : 0 ≤ (e * u).im) (hvv : 0 ≤ (e * v).im)
    (hdist : P + u + v ≠ P)
    {w : I → ℂ} (hw : Continuous w) (hloop : w 1 = w 0)
    (havoid : ∀ s, w s ≠ P + u + v)
    (hhalf : ∀ s, 0 ≤ (e * (w s - P)).im)
    (hlabel : change (fun s => w s - (P + u + v)) ≠ 0) :
    False := by
  by_cases h1 : t = 1
  · apply hdist
    have hv' : v = -u := by
      rw [hv, h1]; simp
    exact obtuse_wall_equal_leg_collapse hv'
  · exact obtuse_wall_no_nonzero_label he ht hv hu hvv hw hloop
      havoid hhalf hlabel

/-- Sharpness, long-leg case: without the supporting-half-plane
containment, a loop about `Y` at a `t > 1` wall configuration
can carry label `2π`.  Explicitly `P = 0`, `u = 1`, `v = -2`
(so `t = 2`, `Y = -1`): the circle loop `Y + exp(2πi s)` avoids
`Y` and has argument change `2π` about `Y`.  Containment in the
supporting half-plane — not the wall geometry — is what kills
the label. -/
theorem obtuse_wall_long_leg_label_sharp :
    change (fun s : I =>
      ((-1 : ℂ) + (Circle.exp (2 * Real.pi * s) : ℂ)) - (-1)) =
      2 * Real.pi := by
  simp only [add_sub_cancel_left]
  exact change_exp_loop

/-- Sharpness, equal-leg case: the collision configuration is
realizable as degenerate parallelogram algebra (`P = 0`, `u = 1`,
`v = -1`, `Y = P`), so distinctness/injectivity hypotheses are
essential — geometry alone does not exclude `t = 1`. -/
theorem obtuse_wall_equal_leg_realizable :
    (0 : ℂ) + 1 + (-1) = 0 := by norm_num

end SquarePeg.SupportLabel
