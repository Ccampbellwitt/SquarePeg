import SquarePeg.SeparatorSweep

/-!
# A connected traversal of an open half-plane

An odd nonvanishing complex reading on a compact connected space
crosses every slope on one connected subset of its right half-plane.
The symmetry need not be an involution. This is used with a squared
midpoint displacement extended across the forbidden parameter orders.
-/

noncomputable section
namespace SquarePeg.Quarter
open Set Exchange

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  {r : X → X} {x y : X → ℝ}

private def coord (a b : ℝ) := (1 + b / (|a| + |b|)) / 2

private theorem side {a b : ℝ} (hb : b ≠ 0) (ha : a = 0) :
    (b < 0 ∧ coord a b = 0) ∨ (0 < b ∧ coord a b = 1) := by
  rcases lt_or_gt_of_ne hb with h|h
  · left; exact ⟨h,by simp [coord,ha,abs_of_neg h,div_neg,div_self hb]⟩
  · right; exact ⟨h,by norm_num [coord,ha,abs_of_pos h,div_self hb]⟩

omit [CompactSpace X] in
private theorem hit (hr : Continuous r) (hx : Continuous x)
    (rx : ∀ p, x (r p) = -x p) (ry : ∀ p, y (r p) = -y p)
    (nz : ∀ p, x p = 0 → y p ≠ 0) (f : X → ℝ)
    (hf : EndTest (fun p => coord (x p) (y p)) f) :
    ∃ p ∈ {p | 0 ≤ x p}, f p = 0 := by
  obtain ⟨q⟩ := (inferInstance : Nonempty X)
  have zero : ∃ p, x p = 0 := by
    rcases le_total (x q) 0 with h|h
    · obtain ⟨p,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ q)
        (mem_univ (r q)) hx.continuousOn (show (0:ℝ) ∈ Icc (x q) (x (r q)) from
          ⟨h,by rw [rx]; linarith⟩)
      exact ⟨p,e⟩
    · obtain ⟨p,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ (r q))
        (mem_univ q) hx.continuousOn (show (0:ℝ) ∈ Icc (x (r q)) (x q) from
          ⟨by rw [rx]; linarith,h⟩)
      exact ⟨p,e⟩
  have signs (p) (h : x p = 0) :
      (f p < 0 ∧ 0 < f (r p)) ∨ (0 < f p ∧ f (r p) < 0) := by
    have k : x (r p) = 0 := by rw [rx,h,neg_zero]
    rcases side (nz p h) h with ⟨h₁,e⟩|⟨h₁,e⟩ <;>
      rcases side (nz _ k) k with ⟨h₂,d⟩|⟨h₂,d⟩
    · linarith [ry p]
    · exact .inl ⟨hf.2.1 _ e,hf.2.2 _ d⟩
    · exact .inr ⟨hf.2.2 _ e,hf.2.1 _ d⟩
    · linarith [ry p]
  by_contra! no
  let A := {p | 0 ≤ x p ∧ f p ≤ 0} ∪ {p | x p ≤ 0 ∧ 0 ≤ f (r p)}
  let B := {p | 0 ≤ x p ∧ 0 ≤ f p} ∪ {p | x p ≤ 0 ∧ f (r p) ≤ 0}
  have ca : IsClosed A :=
    ((isClosed_le continuous_const hx).inter (isClosed_le hf.1 continuous_const)).union
      ((isClosed_le hx continuous_const).inter (isClosed_le continuous_const (hf.1.comp hr)))
  have cb : IsClosed B :=
    ((isClosed_le continuous_const hx).inter (isClosed_le continuous_const hf.1)).union
      ((isClosed_le hx continuous_const).inter (isClosed_le (hf.1.comp hr) continuous_const))
  have sep (p : X) : p ∈ Aᶜ ↔ p ∈ B := by
    change ¬ (0 ≤ x p ∧ f p ≤ 0 ∨ x p ≤ 0 ∧ 0 ≤ f (r p)) ↔
      0 ≤ x p ∧ 0 ≤ f p ∨ x p ≤ 0 ∧ f (r p) ≤ 0
    rcases lt_trichotomy (x p) 0 with h|h|h
    · have ne := no (r p) (show 0 ≤ x (r p) by rw [rx]; linarith)
      simp only [h.le,not_le.mpr h,not_false_eq_true,false_and,true_and,false_or,not_le]
      exact ⟨le_of_lt,fun e => lt_of_le_of_ne e ne⟩
    · rcases signs p h with ⟨u,v⟩|⟨u,v⟩ <;> simp [h,u.le,v.le,not_le.mpr u,not_le.mpr v]
    · have ne := no p (show 0 ≤ x p from h.le)
      simp only [h.le,not_le.mpr h,true_and,false_and,or_false,not_le]
      exact ⟨le_of_lt,fun e => lt_of_le_of_ne e ne.symm⟩
  have cl : IsClopen A := ⟨ca,isClosed_compl_iff.mp ((Set.ext sep).symm ▸ cb)⟩
  obtain ⟨p,h⟩ := zero
  have k : x (r p) = 0 := by rw [rx,h,neg_zero]
  rcases signs p h with ⟨u,v⟩|⟨u,v⟩
  · have all := cl.eq_univ ⟨p,Or.inl ⟨h.ge,u.le⟩⟩
    exact ((sep _).mpr (.inl ⟨k.ge,v.le⟩)) (all ▸ mem_univ _)
  · have all := cl.eq_univ ⟨r p,Or.inl ⟨k.ge,v.le⟩⟩
    exact ((sep _).mpr (.inl ⟨h.ge,u.le⟩)) (all ▸ mem_univ _)

/-- The whole range of slopes occurs with the first coordinate
strictly positive on one connected set. -/
theorem open_half (hr : Continuous r) (hx : Continuous x) (hy : Continuous y)
    (rx : ∀ p, x (r p) = -x p) (ry : ∀ p, y (r p) = -y p)
    (nz : ∀ p, x p = 0 → y p ≠ 0) :
    ∃ S : Set X, IsConnected S ∧ (∀ p ∈ S, 0 < x p) ∧
      ∀ t : ℝ, ∃ p ∈ S, y p = t * x p := by
  let g := fun p => coord (x p) (y p)
  have pos (p) : 0 < |x p| + |y p| := by
    by_cases h : x p = 0
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (nz p h))
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
  have hg : Continuous g :=
    (continuous_const.add (hy.div (hx.abs.add hy.abs) (fun p => (pos p).ne'))).div_const _
  obtain ⟨S,sub,c,im,all⟩ := open_sweep_of_tests g hg _ (isClosed_le continuous_const hx)
    (hit hr hx rx ry nz)
  refine ⟨S,c,?_,?_⟩
  · intro p hp
    have a : g p ∈ Ioo (0:ℝ) 1 := im ▸ mem_image_of_mem g hp
    refine lt_of_le_of_ne (sub hp) ?_
    intro h
    rcases side (nz p h.symm) h.symm with ⟨_,e⟩|⟨_,e⟩
    · exact a.1.ne' e
    · exact a.2.ne e
  intro t
  let f := fun p => y p - t * |x p|
  have endpt (p : X) (h : g p = 0 ∨ g p = 1) : x p = 0 := by
    unfold g coord at h
    have dp := pos p
    rcases h with h|h
    · have e := (div_eq_iff dp.ne').mp (show y p / (|x p| + |y p|) = -1 by linarith)
      exact abs_eq_zero.mp (by linarith [neg_le_abs (y p),abs_nonneg (x p)])
    · have e := (div_eq_iff dp.ne').mp (show y p / (|x p| + |y p|) = 1 by linarith)
      exact abs_eq_zero.mp (by linarith [le_abs_self (y p),abs_nonneg (x p)])
  have ef : EndTest g f := by
    refine ⟨hy.sub (continuous_const.mul hx.abs),?_,?_⟩
    · intro p e
      have h := endpt p (.inl e)
      simp only [f,h,abs_zero,mul_zero,sub_zero]
      rcases side (nz p h) h with ⟨a,_⟩|⟨_,a⟩
      · exact a
      · exact (zero_ne_one (e.symm.trans a)).elim
    · intro p e
      have h := endpt p (.inr e)
      simp only [f,h,abs_zero,mul_zero,sub_zero]
      rcases side (nz p h) h with ⟨_,a⟩|⟨a,_⟩
      · exact (zero_ne_one (a.symm.trans e)).elim
      · exact a
  obtain ⟨p,hp,h⟩ := all f ef
  refine ⟨p,hp,?_⟩
  simpa only [f,abs_of_nonneg (show 0 ≤ x p from sub hp),sub_eq_zero] using h

end SquarePeg.Quarter
