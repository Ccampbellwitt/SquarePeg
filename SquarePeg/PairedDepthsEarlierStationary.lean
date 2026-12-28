import SquarePeg.PairedDepthsEarlierSegments

/-!
# An earlier stationary placement at exactly the original shift

The two zero gap equations suffice for stationarity on a fixed-shift
plane. They give opposite left and right changes, which need not vanish.
-/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {r x H u v w a b s t D h : ℝ}

/-- A genuine stationary placement on the plane of signed shift D. -/
structure FixedShiftStationary (f g : ℝ → ℝ) (D s t h : ℝ) : Prop where
  shift : t-s = D
  pos : 0 < h
  depth : h < min s t
  outer : f s + g t = h
  inner : f (s-h) + g (t-h) = h

theorem FixedShiftStationary.opposite (d : FixedShiftStationary f g D s t h) :
    leftChange f s t h + rightChange g s t h = 0 := by
  unfold leftChange rightChange
  linarith only [d.outer,d.inner]

theorem FixedShiftStationary.bounded (d : FixedShiftStationary f g D s t h)
    (hf : InCone f) (hg : InCone g) :
    max s t < 3 * max (s-h) (t-h) := by
  obtain ⟨l,r⟩ := lt_min_iff.mp d.depth
  have hl := (hf.2 _ (sub_pos.mpr l)).2
  have hr := (hg.2 _ (sub_pos.mpr r)).2
  apply max_lt
  all_goals linarith only [d.inner,hl,hr,le_max_left (s-h) (t-h),le_max_right (s-h) (t-h)]

theorem EarlierSegments.stationary_point (d : EarlierSegments f g F G r x H a b u v w)
    (hf : InCone f) (hg : InCone g) :
    ∃ S T k, FixedShiftStationary f g (x-r) S T k ∧
      S-k = r-w ∧ T-k = x-w := by
  obtain ⟨l,m⟩ := lt_min_iff.mp (d.earlier.2.trans d.move.2)
  let k := earlierHeight f g r x w
  have kp : 0 < k := add_pos (hf.2 _ (sub_pos.mpr l)).1 (hg.2 _ (sub_pos.mpr m)).1
  have o : f (r-w+k) + g (x-w+k) = k := sub_eq_zero.mp d.stationary
  exact ⟨r-w+k,x-w+k,k,⟨by ring,kp,lt_min (by linarith) (by linarith),o,
    by simp only [add_sub_cancel_right]; rfl⟩,add_sub_cancel_right _ _,add_sub_cancel_right _ _⟩

/-- Earlier means that both inner marks strictly decrease. Both
outer marks remain bounded in terms of the original outer cutoff. -/
theorem earlier_stationary (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (h : NonnegativeInner f g (s,t,H)) (gap : H < f s + g t)
    (exact0 : jointMass F G s t H + ((t-s)^2-H^2)/2 = 0) :
    ∃ S T k, FixedShiftStationary f g (t-s) S T k ∧
      S-k < s-H ∧ T-k < t-H ∧ max S T < 3 * max s t := by
  obtain ⟨a,b,u,v,w,d⟩ := earlier_segments hf hg cf cg e j h gap exact0
  obtain ⟨S,T,k,p,l,m⟩ := d.stationary_point hf hg
  rw [show t-H-(s-H) = t-s by ring] at p
  have wp := d.earlier.1
  have hp : 0 < H := h.pos
  have low : max (S-k) (T-k) ≤ max s t :=
    max_le ((show S-k ≤ s by linarith).trans (le_max_left _ _))
      ((show T-k ≤ t by linarith).trans (le_max_right _ _))
  exact ⟨S,T,k,p,by linarith,by linarith,
    (p.bounded hf hg).trans_le (mul_le_mul_of_nonneg_left low (by norm_num))⟩

end SquarePeg.ArcReturn.PairedDepths
