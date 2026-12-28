import SquarePeg.ArcReturnThreeSupports

/-! Positive residuals of a prescribed ratio. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence Filter
open scoped Topology

def Inner (ρ : ℂ → ℝ) (k : ℝ) (U V : ℂ) : Prop :=
  0 < ρ (third U V) ∧ 0 < ρ (fourth U V) ∧ ρ (fourth U V) = k * ρ (third U V)

def positiveRay (k : ℝ) : Circle := bearing (1 + (k:ℂ)*Complex.I)

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ}

theorem positiveRay_ne (kp : 0 < k) : positiveRay k ≠ 1 := by
  intro e
  have j := Exchange.radial (1+(k:ℂ)*Complex.I)
  rw [show bearing _ = 1 from e,Circle.coe_one,mul_one] at j
  have i := congrArg Complex.im j
  simp at i
  linarith

theorem read_inner {U V : ℂ} (kp : 0 < k) (nz : residual ρ U V ≠ 0)
    (hit : bearing (residual ρ U V) = positiveRay k) : Inner ρ k U V := by
  let w := 1+(k:ℂ)*Complex.I
  have h : (↑‖w‖ : ℂ) * residual ρ U V = (↑‖residual ρ U V‖ : ℂ) * w := by
    have a := Exchange.radial (residual ρ U V)
    rw [hit,positiveRay] at a
    nth_rw 1 [← a]
    rw [mul_left_comm,Exchange.radial]
  have r : ‖w‖ * ρ (third U V) = ‖residual ρ U V‖ := by
    simpa [w,residual] using congrArg Complex.re h
  have i : ‖w‖ * ρ (fourth U V) = ‖residual ρ U V‖ * k := by
    simpa [w,residual] using congrArg Complex.im h
  have a : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro e
    simpa [w] using congrArg Complex.re e)
  have b : 0 < ‖residual ρ U V‖ := norm_pos_iff.mpr nz
  refine ⟨pos_of_mul_pos_right (r.symm ▸ b : 0 < ‖w‖ * ρ (third U V)) a.le,
    pos_of_mul_pos_right (i.symm ▸ mul_pos b kp : 0 < ‖w‖ * ρ (fourth U V)) a.le,?_⟩
  apply mul_left_cancel₀ a.ne'
  rw [i,← r]
  ring

def InsideBand (γ : Circle → ℂ) (ρ : ℂ → ℝ) (k h : ℝ) (v : Circle × Circle) :=
  ∃ S : Set (ℝ × Circle), IsCompact S ∧ IsConnected S ∧
    (∀ p ∈ S, Inner ρ k (γ p.2) (γ (rot p.2 p.1))) ∧ (h,v.1) ∈ S ∧ (1-h,v.2) ∈ S

theorem inside_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    {l : ℝ} (lp : 0 < l) (lh : l ≤ 1/2) : ∃ v, InsideBand γ ρ k l v := by
  let r := 1-l
  have rh : 1/2 ≤ r := by unfold r; linarith
  have rp : r < 1 := by unfold r; linarith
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
  obtain ⟨S,cs,con,level,proj⟩ :=
    RelativePhase.spanning_level (a := a) isClosed_empty chH wrap
      (fun _ e => e.elim) (positiveRay k) (positiveRay_ne kp)
  obtain ⟨u,hu⟩ := proj ⟨l,le_rfl,lr⟩
  obtain ⟨v,hv⟩ := proj ⟨r,lr,le_rfl⟩
  let f := fun p : Icc l r × Circle => (p.1.val,p.2)
  have cf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  refine ⟨(u,v),f '' S,cs.image cf,con.image _ cf.continuousOn,?_,
    ⟨_,hu,rfl⟩,⟨_,hv,rfl⟩⟩
  rintro _ ⟨p,hp,rfl⟩
  exact read_inner kp (nz _ _) (level _ hp)

def EndPair (γ : Circle → ℂ) (ρ : ℂ → ℝ) (k : ℝ) (u : Circle × Circle) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ h v, dist (h,v) ((0:ℝ),u) < δ ∧ InsideBand γ ρ k h v

theorem end_pair (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k) :
    ∃ u, EndPair γ ρ k u := by
  let e := fun n : ℕ => (1 / ((n:ℝ)+1))/2
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  have hh (n : ℕ) : e n ≤ 1/2 :=
    div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
      (by simp)) (by norm_num)
  choose w hw using fun n => inside_band c inj cr bd miss wrap kp (hp n) (hh n)
  obtain ⟨u,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (w n))
  have ed : Tendsto (e ∘ φ) atTop (𝓝 0) := by
    simpa [e,Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)).comp hφ.tendsto_atTop
  refine ⟨u,?_⟩
  intro δ hδ
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (ed.prodMk_nhds lim) δ hδ).exists
  exact ⟨_,_,hn,hw (φ n)⟩
end SquarePeg.ArcReturn
