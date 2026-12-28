import SquarePeg.ArcReturnArcPairs

/-! On the half-cylinder the endpoints are confined to one ordering of
two open arcs. The two cuts need only be parallel line supports. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence
open scoped Topology

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ}

theorem upper_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    {r : ℝ} (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ S : Set (Icc ((1:ℝ)/2) r × Circle), IsConnected S ∧
      (∀ p ∈ S, Inner ρ k (γ p.2) (γ (rot p.2 p.1.val))) ∧
      ∀ t, ∃ z, (t,z) ∈ S := by
  let l : ℝ := 1/2
  have lh : l ≤ 1/2 := le_rfl
  have lp : 0 < l := by unfold l; norm_num
  have lr := lh.trans rh
  haveI : ConnectedSpace (Icc l r) := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  have m : Icc l r ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo lp rp
  have nz (t : Icc l r) (w : Circle) :
      residual ρ (γ w) (γ (rot w t.val)) ≠ 0 := fun e =>
    miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne w (m t.property))) e)
  let a : Icc l r := ⟨1/2,lh,rh⟩
  let H : Icc l r × Circle → Circle := fun p => test γ ρ p.1.val p.2
  have cu : Continuous (fun p : Icc l r × Circle => γ p.2) := c.comp continuous_snd
  have cv : Continuous (fun p : Icc l r × Circle => γ (rot p.2 p.1.val)) :=
    c.comp (rot_c continuous_snd (continuous_subtype_val.comp continuous_fst))
  have base := (continuous_const (y := Complex.I)).mul (cv.sub cu)
  have chH : Continuous H := by
    refine continuous_bearing (f := fun p : Icc l r × Circle =>
      residual ρ (γ p.2) (γ (rot p.2 p.1.val))) ?_ (fun p => nz p.1 p.2)
    exact (Complex.continuous_ofReal.comp (cr.comp (cu.add base))).add
      ((Complex.continuous_ofReal.comp (cr.comp (cv.add base))).mul continuous_const)
  obtain ⟨S,_,con,level,proj⟩ :=
    RelativePhase.spanning_level (a := a) isClosed_empty chH wrap
      (fun _ e => e.elim) (positiveRay k) (positiveRay_ne kp)
  exact ⟨S,con,fun p hp => read_inner kp (nz _ _) (level p hp),proj⟩

def px (z : Circle) : ℝ := (z:ℂ).re
def py (z : Circle) : ℝ := (z:ℂ).im

theorem px_c : Continuous px :=
  Complex.continuous_re.comp continuous_subtype_val

theorem py_c : Continuous py :=
  Complex.continuous_im.comp continuous_subtype_val

theorem unit_eq (z : Circle) : px z * px z + py z * py z = 1 := by
  rw [px,py,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,Circle.norm_coe]
  norm_num

def west : Circle := Circle.exp π

@[simp] theorem west_val : (west:ℂ) = -1 := by
  rw [west,Circle.coe_exp,Complex.exp_pi_mul_I]

theorem on_axis {z : Circle} (a : py z = 0) : z = 1 ∨ z = west := by
  have h := unit_eq z
  rw [a] at h
  have f : (px z - 1)*(px z + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp f with p|p
  · left
    apply Circle.ext
    exact Complex.ext (by simpa [px] using sub_eq_zero.mp p) (by simpa [py] using a)
  right
  apply Circle.ext
  exact Complex.ext (by simpa [px] using eq_neg_of_add_eq_zero_left p) (by simpa [py] using a)

theorem opposite (z : Circle) : (rot z (1/2):ℂ) = -(z:ℂ) := by
  simp only [rot,Circle.coe_mul,Circle.coe_exp,show 2*π*(1/2) = π by ring,
    Complex.exp_pi_mul_I,mul_neg_one]

theorem sine_sign {h : ℝ} (lo : 1/2 ≤ h) (hi : h < 1) : sin (2*π*h) ≤ 0 := by
  have a : 0 < 2*π - 2*π*h := by nlinarith [Real.pi_pos]
  have b : 2*π - 2*π*h ≤ π := by nlinarith [Real.pi_pos]
  have t := Real.sin_nonneg_of_nonneg_of_le_pi a.le b
  rw [Real.sin_two_pi_sub] at t
  exact neg_nonneg.mp t

theorem chord_eq (z : Circle) (h : ℝ) :
    px z * py (rot z h) - py z * px (rot z h) = sin (2*π*h) := by
  have a := unit_eq z
  unfold px py at *
  simp only [rot,Circle.coe_mul,Circle.coe_exp,Complex.mul_re,Complex.mul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linear_combination sin (2*π*h)*a

/-- Coordinates have been normalized by a direct similarity. The parameter
1 marks the left support, -1 the right support. -/
structure SplitSlab (γ : Circle → ℂ) : Prop where
  start : γ 1 = 0
  finish : γ west = 1
  bounds : ∀ z, 0 ≤ (γ z).re ∧ (γ z).re ≤ 1
  lower : ∀ z, 0 ≤ py z → (γ z).im ≤ 0
  upper : ∀ z, py z ≤ 0 → 0 ≤ (γ z).im

def OpenSlab (ρ : ℂ → ℝ) := ∀ Q, 0 < ρ Q → 0 < Q.re ∧ Q.re < 1

theorem open_slab (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ) : OpenSlab ρ := by
  intro Q h
  have n : ∀ w, 0 < ‖Q-γ w‖ := fun w => norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun e => h.ne' ((bd _).mpr ⟨w,e.symm⟩)))
  obtain ⟨w,hw⟩ := direction_hit c pos bd h 1
  obtain ⟨v,hv⟩ := direction_hit c pos bd h west
  have a := Exchange.radial (Q-γ w)
  have b := Exchange.radial (Q-γ v)
  rw [hw,Circle.coe_one,mul_one] at a
  rw [hv,west_val,mul_neg_one] at b
  have l := congrArg Complex.re a
  have r := congrArg Complex.re b
  simp only [Complex.ofReal_re,Complex.neg_re,Complex.sub_re] at l r
  constructor <;> linarith [n w,n v,(s.bounds w).1,(s.bounds v).2]

theorem slab_inequalities (o : OpenSlab ρ) {U V : ℂ} (a : Inner ρ k U V) :
    0 < U.re + U.im - V.im ∧ U.re + U.im - V.im < 1 ∧
    0 < V.re + U.im - V.im ∧ V.re + U.im - V.im < 1 := by
  have u := o _ a.1
  have v := o _ a.2.1
  simp only [third,fourth,Complex.add_re,Complex.I_mul_re,Complex.sub_im] at u v
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem no_axis (s : SplitSlab γ) (o : OpenSlab ρ)
    {z w : Circle} (a : Inner ρ k (γ z) (γ w))
    (det : px z * py w - py z * px w ≤ 0) :
    py z ≠ 0 ∧ py w ≠ 0 := by
  obtain ⟨u,v,b,d⟩ := slab_inequalities o a
  constructor
  · intro n
    rcases on_axis n with rfl|rfl
    · simp [px,py] at det
      rw [s.start] at u
      simp at u
      linarith [s.upper w (by simpa [py] using det)]
    · simp [px,py] at det
      rw [s.finish] at v
      simp at v
      linarith [s.lower w (by simpa [py] using det)]
  intro n
  rcases on_axis n with rfl|rfl
  · simp [px,py] at det
    rw [s.start] at b
    simp at b
    linarith [s.lower z (by simpa [py] using det)]
  · simp [px,py] at det
    rw [s.finish] at d
    simp at d
    linarith [s.upper z (by simpa [py] using det)]

end SquarePeg.ArcReturn
