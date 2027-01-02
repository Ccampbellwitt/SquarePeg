import SquarePeg.ActionSweep
import Mathlib.Analysis.Complex.Basic

/-!
# Separated rectangles at limiting radii

An angle bound on a positive radius window gives a lower bound on both
side lengths. Keeping the two bounds separately also rules out the
reversed duplicate. The estimates may depend on the window.
-/
noncomputable section
namespace SquarePeg.PegScale
open Set Filter Topology MeasureTheory
open scoped NNReal

abbrev Params := ℂ × ℂ × ℂ

def onTrace (S : Set ℂ) (ε : ℝ) (m u : ℂ) : Prop :=
  (∃ z ∈ S, dist (m+u) z ≤ ε) ∧ (∃ z ∈ S, dist (m-u) z ≤ ε)

structure AtRadius (S : Set ℂ) (r d ε : ℝ) (z : Params) : Prop where
  first : onTrace S ε z.1 z.2.1
  other : onTrace S ε z.1 z.2.2
  equal : ‖z.2.1‖ = ‖z.2.2‖
  width : |‖z.2.1‖^2-r| ≤ ε
  plus : d ≤ ‖z.2.1+z.2.2‖
  minus : d ≤ ‖z.2.1-z.2.2‖

variable {S : Set ℂ} {a b r d : ℝ} {q : ℝ≥0} {A : AngularLimit a b}
variable {z : Params} {W : Witnesses A q Params} {ε : ℕ → ℝ}

private theorem exact_point (cl : IsClosed S) (te : Tendsto ε atTop (𝓝 0))
    {x : ℂ} {p : ℕ → ℂ} (tp : Tendsto p atTop (𝓝 x))
    (h : ∀ n, ∃ y ∈ S, dist (p n) y ≤ ε n) : x ∈ S := by
  choose y hy e using h
  have t : Tendsto (fun n => dist (p n) (y n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds te
      (fun _ => dist_nonneg) e
  exact cl.mem_of_tendsto (tendsto_of_tendsto_of_dist tp t) (Eventually.of_forall hy)

private theorem exact_ends (cl : IsClosed S) (te : Tendsto ε atTop (𝓝 0))
    {m u : ℂ} {x y : ℕ → ℂ} (tx : Tendsto x atTop (𝓝 m)) (ty : Tendsto y atTop (𝓝 u))
    (h : ∀ n, onTrace S (ε n) (x n) (y n)) : onTrace S 0 m u := by
  have a := exact_point cl te (tx.add ty) (fun n => (h n).1)
  have b := exact_point cl te (tx.sub ty) (fun n => (h n).2)
  exact ⟨⟨_,a,by simp⟩,_,b,by simp⟩

theorem Witnesses.rectangle (cl : IsClosed S) (te : Tendsto ε atTop (𝓝 0))
    (realize : ∀ n t p, W.test n t p → AtRadius S t d (ε n) p)
    (k : W.kept r z) : AtRadius S r d 0 z := by
  obtain ⟨n,s,p,tn,ts,tp,h⟩ := k
  have f := fun i => realize _ _ _ (h i)
  have u := (continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp tp))
  have v := (continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp tp))
  exact ⟨exact_ends cl (te.comp tn) (continuous_fst.continuousAt.tendsto.comp tp) u (fun i => (f i).first),
    exact_ends cl (te.comp tn) (continuous_fst.continuousAt.tendsto.comp tp) v (fun i => (f i).other),
    tendsto_nhds_unique u.norm (v.norm.congr' (Eventually.of_forall fun i => (f i).equal.symm)),
    le_of_tendsto_of_tendsto ((u.norm.pow 2).sub ts).abs (te.comp tn)
      (Eventually.of_forall fun i => (f i).width),
    ge_of_tendsto (u.add v).norm (Eventually.of_forall fun i => (f i).plus),
    ge_of_tendsto (u.sub v).norm (Eventually.of_forall fun i => (f i).minus)⟩

def fourMarks (S : Set ℂ) (r d : ℝ) (z : Params) : Prop :=
  let m := z.1
  let u := z.2.1
  let v := z.2.2
  m+u ∈ S ∧ m-u ∈ S ∧ m+v ∈ S ∧ m-v ∈ S ∧
  ‖u‖^2 = r ∧ ‖u‖ = ‖v‖ ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧
  d ≤ ‖u+v‖ ∧ d ≤ ‖u-v‖

theorem AtRadius.four (h : AtRadius S r d 0 z) (p : 0 < r) (k : 0 < d) :
    fourMarks S r d z := by
  have trace {x : ℂ} : (∃ y ∈ S, dist x y ≤ 0) → x ∈ S := by
    rintro ⟨y,hy,l⟩
    rwa [dist_le_zero.mp l]
  have f := sub_eq_zero.mp (abs_nonpos_iff.mp h.width)
  have u : z.2.1 ≠ 0 := by
    intro e
    simp [e] at f
    exact p.ne f
  have v : z.2.2 ≠ 0 := norm_ne_zero_iff.mp (h.equal ▸ norm_ne_zero_iff.mpr u)
  exact ⟨trace h.first.1,trace h.first.2,trace h.other.1,trace h.other.2,f,h.equal,u,v,
    sub_ne_zero.mp (norm_pos_iff.mp (k.trans_le h.minus)),
    fun e => (norm_pos_iff.mp (k.trans_le h.plus)) (by rw [e,neg_add_cancel]),
    h.plus,h.minus⟩

theorem Witnesses.four_positive (cl : IsClosed S) (te : Tendsto ε atTop (𝓝 0))
    (realize : ∀ n t p, W.test n t p → AtRadius S t d (ε n) p)
    (pa : 0 < a) (ab : a ≤ b) (pd : 0 < d) {δ : ℝ}
    (fall : ∀ᶠ n in atTop, A.seq n b + δ ≤ A.seq n a)
    (l : (q : ℝ)*(b-a) < δ) :
    0 < volume {t ∈ Icc a b | ∃ p, W.kept t p ∧ fourMarks S t d p} := by
  apply lt_of_lt_of_le (W.positive ab fall l)
  apply measure_mono
  rintro t ⟨⟨p,_,k⟩,ht⟩
  exact ⟨ht,p,k,(W.rectangle cl te realize k).four (pa.trans_le ht.1) pd⟩

end SquarePeg.PegScale
