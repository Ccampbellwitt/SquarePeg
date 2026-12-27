import SquarePeg.LongSweep
import SquarePeg.ForceComponent
import SquarePeg.ShortRectangleFamily

/-!
# Simultaneous size and angle tests on short arcs

Keep all hits of a left semicircle of directions. Each such hit can
be relabeled to lie on a short arc, and the relabeling on this compact
set extends to a continuous map on the ambient space of quadruples.
Consequently both requests can depend on the relabeled configuration.
-/

noncomputable section
namespace SquarePeg.SweepForcing
open Set Real Exchange ChartBundle InvariantFour TurnLabels CornerShape
  GapSlice PrincipalRays ShortRectangles ShortRectangleFamily LongSweep ForceComponent
open scoped unitInterval

variable {γ : ℝ → ℂ} {b : I → ℝ} {β η e r m M : ℝ} {q : Four}

private theorem near (D : ChartData γ)
    (he : e ≤ 1/2) (hem : e ≤ η/2)
    (far : ∀ u v : ℝ, v-u ∈ Icc e (1-e) → r ≤ ‖γ v - γ u‖)
    (hb : β ∈ Ioo (0:ℝ) e) (hq : q ∈ roots γ β) (hl : Allowed D q)
    (hs : PhysicalLevel.side q < r) :
    (middle D q < 1/2 ∧ Arc γ η q) ∨
    (1/2 < middle D q ∧ Arc γ η (rot (rot q))) := by
  obtain ⟨a,b,d,c,u,v,w,z,rfl,eq⟩ := coordinates D ⟨hb.1,by linarith [hb.2]⟩ hq
  have hnear : ‖γ d - γ b‖ < r := hl.2.2.2.trans_lt hs
  simp only [middle,D.gap_eq v (show d < b+1 by linarith)]
  rcases lt_or_ge (d-b) e with h|h
  · exact Or.inl ⟨h.trans_le he,a,b,d,c,u,v,w,z,by linarith [hb.2],rfl⟩
  have hd : 1-e < d-b := lt_of_not_ge (fun l => (not_le.mpr hnear) (far b d ⟨h,l⟩))
  refine Or.inr ⟨by linarith,d,c,a+1,b+1,w,z,by linarith,by linarith,by linarith,?_⟩
  rw [D.periodic a,D.periodic b]
  rfl

/-- The two relabelings agree in size and shape. Their domains are
disjoint closed sets, so the ambient test can use a single map. -/
theorem relabel (D : ChartData γ) {K : Set Four} (ck : IsCompact K)
    (ok : ∀ q ∈ K, Allowed D q)
    (loc : ∀ q ∈ K, (middle D q < 1/2 ∧ Arc γ η q) ∨
      (1/2 < middle D q ∧ Arc γ η (rot (rot q)))) :
    ∃ P : Four → Four, Continuous P ∧ ∀ q ∈ K, Allowed D (P q) ∧
      Arc γ η (P q) ∧ PhysicalLevel.side (P q) = PhysicalLevel.side q ∧
      corner D (P q) = corner D q := by
  let L := {q ∈ K | middle D q ≤ 1/2}
  let R := {q ∈ K | 1/2 ≤ middle D q}
  have cm : ContinuousOn (middle D) K :=
    (continuous_middle D).mono (fun q hq => (ok q hq).1)
  have cl : IsClosed L := ck.isClosed.isClosed_le cm continuousOn_const
  have cr : IsClosed R := ck.isClosed.isClosed_le continuousOn_const cm
  have dis : Disjoint L R := by
    refine disjoint_left.mpr (fun q l r => ?_)
    rcases loc q l.1 with h|h
    · exact (not_le.mpr h.1) r.2
    · exact (not_le.mpr h.1) l.2
  obtain ⟨w,lw,rw',_⟩ := exists_continuous_zero_one_of_isClosed cl cr dis
  let P : Four → Four := fun q => (1-w q) • q + w q • rot (rot q)
  have cp : Continuous P := ((continuous_const.sub w.continuous).smul continuous_id).add
    (w.continuous.smul (continuous_rot.comp continuous_rot))
  refine ⟨P,cp,?_⟩
  intro q hq
  rcases loc q hq with h|h
  · have eq : P q = q := by simp [P,lw (show q ∈ L from ⟨hq,h.1.le⟩)]
    rw [eq]
    exact ⟨ok q hq,h.2,rfl,rfl⟩
  · have eq : P q = rot (rot q) := by simp [P,rw' (show q ∈ R from ⟨hq,h.1.le⟩)]
    rw [eq]
    have s := twice (ok q hq)
    exact ⟨s.1,h.2,s.2⟩


/-- Before relabeling, collect every hit with spacing on the path b. -/
def hits (D : ChartData γ) (b : I → ℝ) : Set Four :=
  {q | (∃ t : I, q ∈ roots γ (b t)) ∧ selected D q ∧ ∃ s : I, Shape D q s}

theorem compact_hits (D : ChartData γ) (cb : Continuous b)
    (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) : IsCompact (hits D b) := by
  let w : I × PhysicalLevel.Family → ℂ := fun p => ray p.1
  have cw : Continuous w := continuous_ray.comp continuous_fst
  let v := fun p : I × PhysicalLevel.Family => p.2.2
  have cv : Continuous v := continuous_snd.comp continuous_snd
  have e : hits D b = v '' PrincipalSweep.hits D b w := by
    ext q
    constructor
    · rintro ⟨⟨t,hq⟩,hl,s,hs⟩
      exact ⟨(s,t,q),⟨hq,hl,hs⟩,rfl⟩
    · rintro ⟨⟨s,t,p⟩,⟨hp,hl,hs⟩,rfl⟩
      exact ⟨⟨t,hp⟩,hl,s,hs⟩
  rw [e]
  exact (PrincipalSweep.compact_hits D cb hb cw).image cv

theorem allowed_hits (D : ChartData γ) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (h : q ∈ hits D b) : Allowed D q := by
  obtain ⟨⟨t,hq⟩,hl,_,hs⟩ := h
  exact allowed_of_shape (ordered_root D (hb t) hq) hq.1 hl hs

theorem force_image (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (hm : m ≤ M)
    (lo : ∀ q ∈ roots γ (b 0), PhysicalLevel.side q ≤ m)
    (hi : ∀ q ∈ roots γ (b 1), M ≤ PhysicalLevel.side q)
    {P : Four → Four} (cp : Continuous P)
    (keep : ∀ q ∈ hits D b, PhysicalLevel.side (P q) = PhysicalLevel.side q ∧
      corner D (P q) = corner D q) :
    Forces (P '' hits D b) (Demand D m M) := by
  intro f g cf cg
  let w : PhysicalLevel.Family → ℂ := fun p => ray (f (P p.2))
  have cw : Continuous w := continuous_ray.comp (cf.comp (cp.comp continuous_snd))
  obtain ⟨S,hs,_,ks,cover⟩ := crossing D hn cb hb cw (fun _ => norm_ray _)
  let d : PhysicalLevel.Family → ℝ := fun p => PhysicalLevel.side p.2 - level m M (g (P p.2))
  have cd : Continuous d := by unfold d PhysicalLevel.side level; fun_prop
  have span (u : I) : level m M u ∈ Icc m M := by
    unfold level
    exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm) u.2.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hm) u.2.2]⟩
  obtain ⟨p,hp⟩ := cover 0
  obtain ⟨q,hq⟩ := cover 1
  have low : d (0,p) ≤ 0 := sub_nonpos.mpr ((lo p (hs hp).1.1).trans (span _).1)
  have high : 0 ≤ d (1,q) := sub_nonneg.mpr ((span _).2.trans (hi q (hs hq).1.1))
  obtain ⟨⟨t,z⟩,hz,hzero⟩ := ks.isPreconnected.intermediate_value hp hq cd.continuousOn
    (show (0:ℝ) ∈ Icc (d (0,p)) (d (1,q)) from ⟨low,high⟩)
  have mem : z ∈ hits D b := ⟨⟨t,(hs hz).1.1⟩,(hs hz).2,f (P z),(hs hz).1.2⟩
  refine ⟨P z,⟨z,mem,rfl⟩,?_,(keep z mem).1.trans (sub_eq_zero.mp hzero)⟩
  unfold Shape
  rw [(keep z mem).2]
  exact (hs hz).1.2


/-- The upper end M of the physical size band depends only on the
requested parameter length. The lower end may tend to zero. -/
theorem short (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hη : 0 < η) :
    ∃ M > (0:ℝ), ∀ m ∈ Ioo (0:ℝ) M, ∃ K : Set Four, IsCompact K ∧
      (∀ q ∈ K, Allowed D q ∧ Arc γ η q) ∧ Forces K (Demand D m M) := by
  let e := min (η/2) (1/4)
  have he : 0 < e := lt_min (half_pos hη) (by norm_num)
  have he' : e ≤ 1/2 := (min_le_right _ _).trans (by norm_num)
  have hem : e ≤ η/2 := min_le_left _ _
  obtain ⟨r,hr,far⟩ := gap_floor D he he'
  obtain ⟨m,hm,sm⟩ := PhysicalLevel.side_small D hr
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min he hm)
  obtain ⟨ye,ym⟩ := lt_min_iff.mp hy'
  obtain ⟨M,hM,floorD⟩ := band_separation D hy
  refine ⟨M,hM,?_⟩
  intro m hm₀
  obtain ⟨n,hn',tiny⟩ := PhysicalLevel.side_small D hm₀.1
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hy hn')
  obtain ⟨xy,xn⟩ := lt_min_iff.mp hx'
  let b := fun t : I => x + (y-x) * t
  have cb : Continuous b := by unfold b; fun_prop
  have hb (t : I) : b t ∈ Ioc (0 : ℝ) y := by
    unfold b
    exact ⟨add_pos_of_pos_of_nonneg hx (mul_nonneg (sub_nonneg.mpr xy.le) t.property.1),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr xy.le) t.property.2]⟩
  have hb' (t : I) : b t ∈ Ioo (0:ℝ) 1 := ⟨(hb t).1,by linarith [(hb t).2]⟩
  have ck := compact_hits D cb hb'
  have ok : ∀ q ∈ hits D b, Allowed D q := fun _ hq => allowed_hits D hb' hq
  have loc : ∀ q ∈ hits D b, (middle D q < 1/2 ∧ Arc γ η q) ∨
      (1/2 < middle D q ∧ Arc γ η (rot (rot q))) := by
    intro q hq
    obtain ⟨t,h⟩ := hq.1
    exact near D he' hem far ⟨(hb t).1,(hb t).2.trans_lt ye⟩ h (ok q hq)
      (sm _ ⟨(hb t).1,(hb t).2.trans_lt ym⟩ q h)
  obtain ⟨P,cp,hP⟩ := relabel D ck ok loc
  refine ⟨P '' hits D b,ck.image cp,?_,
    force_image D hn cb hb' hm₀.2.le ?_ ?_ cp (fun _ h => (hP _ h).2.2)⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨(hP _ hq).1,(hP _ hq).2.1⟩
  · intro q hq
    exact (tiny x ⟨hx,xn⟩ q (by simpa [b] using hq)).le
  · intro q hq
    have hsep := floorD q ⟨y,⟨le_rfl,by linarith⟩,by simpa [b] using hq⟩
    unfold PhysicalLevel.side
    rw [norm_sub_rev]
    exact (le_min_iff.mp (le_min_iff.mp hsep).1).1

end SquarePeg.SweepForcing
end
