import SquarePeg.OuterGap
import SquarePeg.HullFrame
import SquarePeg.SupportReading

/-!
# One long gap excludes two nonzero opposite indices

The angular readings are on arcs of the given curve. No interior
or exterior condition on a fourth point enters the gap argument.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Real AlignedIncidence Filter Topology

variable {γ : ℝ → ℂ} {k : Chart γ} {u v w : ℝ}

private theorem turn_lift (z : Circle) :
    ∃ r : ℝ, Circle.exp (2*π*r) = z := by
  refine ⟨Complex.arg z / (2*π),?_⟩
  rw [mul_div_cancel₀ _ (by positivity : 2*π ≠ 0),Circle.exp_arg]

private theorem face_div {n z x : ℂ} (hn : n ≠ 0) (bd : proj n z ≤ proj n x) :
    0 ≤ ((z-x) / (bearing (-n) : ℂ)).re := by
  have pos := norm_pos_iff.mpr (neg_ne_zero.mpr hn)
  have rad : (‖-n‖ : ℂ) * (bearing (-n) : ℂ) = -n := Complex.norm_mul_exp_arg_mul_I _
  have eq : (z-x) / (bearing (-n) : ℂ) = (‖-n‖ : ℂ) * ((z-x) / -n) := by
    apply (div_eq_iff (Circle.coe_ne_zero _)).mpr
    rw [mul_right_comm,rad,mul_div_cancel₀ _ (neg_ne_zero.mpr hn)]
  rw [eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_nonneg pos.le
  rw [Complex.div_re,← add_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp only [Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im]
  unfold proj at bd
  linarith

/-- A lifted change of more than half a turn puts the center behind
the actual arc, including when the center is off the curve. -/
theorem angle_behind {p : ℂ} {θ : ℝ → ℝ} (le : v ≤ w)
    (away : ∀ z ∈ Icc v w, γ z ≠ p) (ct : ContinuousOn θ (Icc v w))
    (lift : ∀ z ∈ Icc v w, Circle.exp (2*π*θ z) = bearing (γ z - p))
    (far : 1/2 < |θ w - θ v|) : Behind γ (Icc v w) p := by
  intro n hn
  by_contra! bd
  obtain ⟨A,hA⟩ := turn_lift (bearing (-n))
  have h := Support.chord_half_turn isPreconnected_Icc ct A (fun z => γ z - p)
    (fun z hz => sub_ne_zero.mpr (away z hz)) lift
    (fun z hz => by rw [hA]; exact face_div hn (bd z hz))
    (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  exact not_le_of_gt far h

theorem Chart.behind (k : Chart γ) (cg : Continuous γ) (le : v ≤ w)
    (away : ∀ z ∈ Icc v w, γ z ≠ γ u)
    (far : 1/2 < |k.χ (γ u) (γ w) - k.χ (γ u) (γ v)|) :
    Behind γ (Icc v w) (γ u) := by
  obtain ⟨r,hr⟩ := turn_lift (k.α (γ u))
  let θ := fun z => k.χ (γ u) (γ z) + r
  have ct : ContinuousOn θ (Icc v w) := by
    have c : ContinuousOn (fun z => k.χ (γ u) (γ z)) (Icc v w) :=
      k.cont.comp (continuous_const.prodMk cg).continuousOn
        (fun z hz => ⟨k.boundary _,mem_range_self _,(away z hz).symm⟩)
    exact c.add continuousOn_const
  apply angle_behind le away ct
  · intro z hz
    dsimp [θ]
    rw [mul_add,Circle.exp_add,hr,k.lift _ (k.boundary u) _ (away z hz).symm,div_mul_cancel]
  simpa [θ] using far

variable {T : Type*} [TopologicalSpace T]
  {c d b : T → ℝ}

/-- These actual angular changes each exceed half a turn when the
respective index closed by a chord is nonzero. -/
theorem Chart.outer (k : Chart γ) (cg : Continuous γ) (per : Function.Periodic γ 1)
    (inj : ∀ m M, M-m < 1 → InjOn γ (Icc m M)) (cc : Continuous c) (cb : Continuous b)
    (ord : ∀ t, c t < d t ∧ d t < b t ∧ b t < c t + 1)
    (l : ∀ t, 1/2 < |k.χ (γ (c t)) (γ (b t)) - k.χ (γ (c t)) (γ (d t))|)
    (r : ∀ t, 1/2 < |k.χ (γ (b t)) (γ (d t)) - k.χ (γ (b t)) (γ (c t))|) :
    Outer γ c b := by
  have lt (t : T) := (ord t).1.trans (ord t).2.1
  have sep (t : T) := inj (c t) (b t) (by linarith [(ord t).2.2])
  refine ⟨cg,per,inj,cc,cb,lt,?_,?_⟩
  · intro t
    refine (k.behind cg (ord t).2.1.le ?_ (l t)).mono
      (Icc_subset_Icc (ord t).1.le le_rfl)
    intro z hz e
    exact ((ord t).1.trans_le hz.1).ne' (sep t ⟨(ord t).1.le.trans hz.1,hz.2⟩
      (left_mem_Icc.mpr (lt t).le) e)
  intro t
  refine (k.behind cg (ord t).1.le ?_ (r t)).mono
    (Icc_subset_Icc le_rfl (ord t).2.1.le)
  intro z hz e
  exact (hz.2.trans_lt (ord t).2.1).ne (sep t ⟨hz.1,hz.2.trans (ord t).2.1.le⟩
    (right_mem_Icc.mpr (lt t).le) e)


namespace Frame
variable {p : T → ℂ} {n q x y : ℤ} (a : Frame k b c d p)
  (prev : ∀ t, k.χ (p t) (γ (b t)) - k.χ (p t) (γ (c t)) - 1/4 = n)
  (diag : ∀ t, k.χ (p t) (γ (d t)) - k.χ (p t) (γ (c t)) - 1/8 = q)
  (fx : ∀ t, k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
  (gy : ∀ t, k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)

private theorem off_eighth {z : ℝ} {j : ℤ} (ne : j ≠ 0) (e : z = 1/8+j) :
    1/2 < |z| := by
  rcases show j ≤ -1 ∨ 1 ≤ j by omega with h|h
  · have r : (j:ℝ) ≤ -1 := by exact_mod_cast h
    linarith [neg_le_abs z]
  have r : 1 ≤ (j:ℝ) := by exact_mod_cast h
  linarith [le_abs_self z]

include a prev diag fx gy
/-- The lift of B for the positive order C,D,B is b+1.
The variables n,q,x,y are all measured at the same parent. -/
theorem outer (left : n-q-x ≠ 0) (right : q-y ≠ 0) :
    Outer γ c (fun t => b t+1) := by
  apply k.outer (d := d) a.cg a.per a.inj a.cc (a.cb.add continuous_const)
  · intro t
    exact ⟨(a.ord t).2.1,(a.ord t).2.2,by linarith [(a.ord t).1]⟩
  · intro t
    apply off_eighth left
    rw [a.per]
    push_cast
    have f := fx t
    unfold Chart.X at f
    linarith [prev t,diag t]
  intro t
  apply off_eighth right
  rw [a.per]
  push_cast
  have g := gy t
  unfold Chart.Y at g
  linarith [diag t]

variable [PreconnectedSpace T] {f g : ℕ → T} {A : ℝ}
theorem long_BC (l : Tendsto (c ∘ f) atTop (𝓝 A))
    (h : Tendsto (fun j => b (g j)+1) atTop (𝓝 A)) : n-q-x = 0 ∨ q-y = 0 := by
  by_contra! ne
  exact (a.outer prev diag fx gy ne.1 ne.2).no_common (g := g) l h

/-- No condition on the remote end, on a winding selector or on
the convex hull location of the missing vertex is needed. -/
theorem neutral (np : n = 0) (nq : q = 0) (t : x+y = 0)
    (l : Tendsto (c ∘ f) atTop (𝓝 A))
    (h : Tendsto (fun j => b (g j)+1) atTop (𝓝 A)) : x = 0 ∧ y = 0 := by
  have := a.long_BC prev diag fx gy l h
  omega

end Frame
end SquarePeg.Hull
