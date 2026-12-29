import SquarePeg.NestedChain
import SquarePeg.NestedDot
import SquarePeg.NestedTurn
import SquarePeg.ShortRectangles

/-! # A sweeping connected family cannot have uniformly small acute gaps -/
noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Transport ChartBundle

variable {γ : ℝ → ℂ} {a : Sectors γ}

/-- If the acute reading is close enough to the base, the leg lies near one
of the two ends of the lifted parameter strip, uniformly over the family. -/
private theorem leg_end (D : ChartData γ) (h : Calibrated a) {η : ℝ}
    (hp : 0 < η) (hm : η ≤ 1/2) :
    ∃ δ > (0:ℝ), ∀ {j : Test} {A : Set Plane}, wing j → A ⊆ live j γ →
      IsConnected A → (∀ p ∈ A, acuteGap a j p < δ) →
      (∀ p ∈ A, leg j p - base j p < η) ∨
      (∀ p ∈ A, 1-η < leg j p - base j p) := by
  obtain ⟨r,rp,far⟩ := ShortRectangles.gap_floor D hp hm
  obtain ⟨δ,dp,near⟩ := h.small rp
  refine ⟨δ,dp,?_⟩
  intro j A w m cn tiny
  let f := fun p => leg j p - base j p
  have outside : ∀ p ∈ A, f p < η ∨ 1-η < f p := by
    intro p mp
    have s := near (base j p, reading j a p) ⟨(acuteGap_mem h (m mp)).1,tiny p mp⟩
    have k := lt_of_le_of_lt (triangle_dots h w (m mp)).2.2.2 s
    rw [dist_comm,dist_eq_norm_sub] at k
    by_contra! mid
    exact not_le.mpr k (far _ _ mid)
  have cf : Continuous f := (leg_cont j).sub (base_cont j)
  have half : (1:ℝ)/2 ≤ 1-η := by linarith
  have nz : ∀ p ∈ A, f p - 1/2 ≠ 0 := by
    intro p mp
    rcases outside p mp with t|t
    · exact sub_ne_zero.mpr (t.trans_le hm).ne
    · exact sub_ne_zero.mpr (half.trans_lt t).ne'
  rcases fixed_sign cn (cf.sub (continuous_const (y := (1:ℝ)/2))).continuousOn nz with l|r
  · left
    intro p mp
    have q : f p - 1/2 < 0 := l p mp
    exact (outside p mp).resolve_right (not_lt.mpr ((sub_neg.mp q).le.trans half))
  · right
    intro p mp
    have q : 0 < f p - 1/2 := r p mp
    exact (outside p mp).resolve_left (not_lt.mpr (hm.trans (sub_pos.mp q).le))

/-- The bound is independent of the wing and of the connected set.
Only the two endpoint base values are used from the interval hypothesis. -/
theorem small_excluded (D : ChartData γ) (h : Calibrated a) {b c : ℝ} (lt : b < c) :
    ∃ δ > (0:ℝ), ∀ {j : Test} {A : Set Plane}, wing j → A ⊆ live j γ →
      IsConnected A → Icc b c ⊆ base j '' A →
      (∀ p ∈ A, acuteGap a j p < δ) → False := by
  obtain ⟨ε,ep,sweep⟩ := short_sweep D lt
  let η := min (ε/2) (1/2)
  have hp : 0 < η := lt_min (half_pos ep) (by norm_num)
  have he : η ≤ ε/2 := min_le_left _ _
  obtain ⟨δ,dp,ends⟩ := leg_end D h hp (min_le_right _ _)
  refine ⟨min δ η,lt_min dp hp,?_⟩
  intro j A w m cn onto tiny
  letI : ConnectedSpace A := isConnected_iff_connectedSpace.mp cn
  let H := fun p : A => base j p.val
  let X := fun p : A => leg j p.val
  let Y := fun p : A => reading j a p.val
  have ch : Continuous H := (base_cont j).comp continuous_subtype_val
  have cx : Continuous X := (leg_cont j).comp continuous_subtype_val
  have cy : Continuous Y := continuousOn_iff_continuous_restrict.mp
    ((continuous_read j h).mono m)
  have hx (p : A) : H p < X p := (leg_mem j (m p.property).1).1
  have xh (p : A) : X p < H p + 1 := (leg_mem j (m p.property).1).2
  have hy (p : A) : H p < Y p := (read j h (m p.property)).1.1
  have yh (p : A) : Y p - H p < η := (lt_min_iff.mp (tiny p p.property)).2
  obtain ⟨u,hu,bu⟩ := onto (left_mem_Icc.mpr lt.le)
  obtain ⟨v,hv,cv⟩ := onto (right_mem_Icc.mpr lt.le)
  let s : A := ⟨u,hu⟩
  let t : A := ⟨v,hv⟩
  have sb : H s = b := bu
  have tc : H t = c := cv
  have dots (p : A) := triangle_dots h w (m p.property)
  rcases ends w m cn (fun p mp => (lt_min_iff.mp (tiny p mp)).1) with lo|hi
  · have xshort (p : A) : X p - H p < η := lo p p.property
    rcases Transport.order j h cn m with yx|xy
    · apply sweep H Y X ch cy cx
      · exact fun p => ⟨hy p,yx p p.property,by linarith [xshort p]⟩
      · exact fun p => (dots p).2.1
      · exact ⟨s,by linarith [yh s]⟩
      · exact ⟨t,by linarith [hy t]⟩
    · apply sweep H X Y ch cx cy
      · exact fun p => ⟨hx p,xy p p.property,by linarith [yh p]⟩
      · exact fun p => (dots p).1
      · exact ⟨s,by linarith [xshort s]⟩
      · exact ⟨t,by linarith [hx t]⟩
  · apply sweep (fun p => X p - 1) H Y (cx.sub continuous_const) ch cy
    · intro p
      have k : 1-η < X p - H p := hi p p.property
      exact ⟨by linarith [xh p],hy p,by linarith [yh p]⟩
    · intro p
      rw [D.periodic.sub_eq]
      exact (dots p).2.2.1
    · exact ⟨s,by linarith⟩
    · exact ⟨t,by linarith⟩

end SquarePeg.Nested
end
