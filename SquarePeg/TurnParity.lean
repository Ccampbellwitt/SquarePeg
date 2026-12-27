import SquarePeg.TurnIndex
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Turn index for a sign reversal

On faces with nonzero flux the increment agrees with a potential difference,
either exactly or modulo the whole turns. Integer face flux preserves this
congruence. The potential differences telescope to the two end weights since
there is no lateral flux on a sufficiently fine grid.
-/

noncomputable section
namespace SquarePeg.TurnIndex
open Real Grid Finset Filter
open scoped unitInterval

namespace Parity

variable {G : Cube → Value} {n : ℕ}

private def front (G : Cube → Value) (n : ℕ) (t : I) (j k : ℕ) : ℝ :=
  flux (G (t,node n j,node n k)) (G (t,node n (j+1),node n k))
    (G (t,node n j,node n (k+1))) (G (t,node n (j+1),node n (k+1)))

private def F₁ (G : Cube → Value) (n : ℕ) : Grid.Array :=
  fun i => front G n (node n i)

private def F₂ (G : Cube → Value) (n : ℕ) : Grid.Array :=
  let g := sample G n
  fun i j k => flux (g i j k) (g (i+1) j k) (g i j (k+1)) (g (i+1) j (k+1))

private def F₃ (G : Cube → Value) (n : ℕ) : Grid.Array :=
  let g := sample G n
  fun i j k => flux (g i j k) (g (i+1) j k) (g i (j+1) k) (g (i+1) (j+1) k)

private def weighted (L : Value → ℝ) (G : Cube → Value) (n : ℕ)
    (F : Grid.Array) : Grid.Array :=
  fun i j k => L (sample G n i j k) * F i j k

/-- The second pair of coordinates is ordered (first,third), hence
the minus sign in the divergence. -/
private theorem cancel (G : Cube → Value) (n i j k : ℕ) :
    d₁ (F₁ G n) i j k - d₂ (F₂ G n) i j k + d₃ (F₃ G n) i j k = 0 := by
  let g := sample G n
  let u : Grid.Array := fun i j k => delta (g i j k).1 (g (i+1) j k).1
  let v : Grid.Array := fun i j k => delta (g i j k).1 (g i (j+1) k).1
  let w : Grid.Array := fun i j k => delta (g i j k).1 (g i j (k+1)).1
  have h := congrArg (fun a : ℝ => a / (2*π)) (div_curl u v w i j k)
  simp only [d₁, d₂, d₃, curl₁, curl₂, curl₃, u, v, w, g, sample, point, add_div,
    sub_div, zero_div] at h
  simp only [d₁, d₂, d₃, F₁, F₂, F₃, front, sample, point, flux, faceChange, sub_div]
  linarith only [h]

private theorem product_rule (G : Cube → Value) (n : ℕ) (L : Value → ℝ) (i j k : ℕ) :
    entry (fun a b => L b - L a) G n i j k =
      d₁ (weighted L G n (F₁ G n)) i j k -
      d₂ (weighted L G n (F₂ G n)) i j k +
      d₃ (weighted L G n (F₃ G n)) i j k := by
  have h := congrArg (L (sample G n i j k) * ·) (cancel G n i j k)
  simp only [entry, form, d₁, d₂, d₃, weighted, F₁, F₂, F₃, front, sample, point] at h ⊢
  linarith only [h]

private def Interior (G : Cube → Value) (x : Cube) : Prop :=
  (G x).2 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1

private def Good (G : Cube → Value) (Q : Value → Value → Prop) (n : ℕ) (x : Cube) : Prop :=
  Interior G x ∧ ∀ y, dist y x ≤ 1 / (n : ℝ) → Q (G y) (G x)

private structure Mesh (G : Cube → Value) (Q : Value → Value → Prop) (n : ℕ) : Prop where
  first : ∀ i j k, j < n → k < n → F₁ G n i j k ≠ 0 → Good G Q n (point n i j k)
  second : ∀ i j k, i < n → k < n → F₂ G n i j k ≠ 0 → Good G Q n (point n i j k)
  third : ∀ i j k, i < n → j < n → F₃ G n i j k ≠ 0 → Good G Q n (point n i j k)

section Local
open Set Metric

/-- A local relation near the zero set holds across every incoming edge
whose terminal face carries flux. -/
private theorem meshes (cg : Continuous G) (hs : Safe G) (Q : Value → Value → Prop)
    (hq : ∀ x, (G x).1 = 0 → ∃ W : Set Cube, IsOpen W ∧ x ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, Q (G a) (G b)) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ Mesh G Q n := by
  have op : IsOpen {x : Cube | Interior G x} :=
    (isOpen_ne.preimage cg.snd).inter
      ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
        ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
          ((isOpen_ne.preimage (continuous_snd.comp continuous_snd)).inter
            (isOpen_ne.preimage (continuous_snd.comp continuous_snd)))))
  let good := fun U : Set Cube =>
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, flux (G a) (G b) (G c) (G d) = 0) ∨
      ((∀ a ∈ U, Interior G a) ∧ ∀ a ∈ U, ∀ b ∈ U, Q (G a) (G b))
  let cover := {U | IsOpen U ∧ good U}
  have full : (Set.univ : Set Cube) ⊆ ⋃₀ cover := by
    intro x _
    by_cases hx : (G x).1 = 0
    · obtain ⟨W,ow,xw,hW⟩ := hq x hx
      exact mem_sUnion.mpr ⟨W ∩ {y | Interior G y}, ⟨ow.inter op,
        .inr ⟨fun _ hy => hy.2, fun a ha b hb => hW a ha.1 b hb.1⟩⟩, xw, hs x hx⟩
    obtain ⟨r,hr,hc⟩ := delta_curl hx
    refine mem_sUnion.mpr ⟨(fun z => (G z).1) ⁻¹' ball (G x).1 r,
      ⟨isOpen_ball.preimage cg.fst, .inl ?_⟩, mem_ball_self hr⟩
    intro a ha b hb c hc' d hd
    unfold flux faceChange
    rw [hc _ _ _ _ ha hb hc' hd, zero_div]
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hsmall
  have gate (a b c d : Cube) (hb : dist b a < δ) (hc : dist c a < δ)
      (hd : dist d a < δ) (hne : flux (G a) (G b) (G c) (G d) ≠ 0) : Good G Q n a := by
    obtain ⟨U,hU,sub⟩ := small a (Set.mem_univ a)
    have ha := sub (mem_ball_self hδ)
    rcases hU.2 with zero | ⟨inside,rel⟩
    · exact (hne (zero a ha b (sub hb) c (sub hc) d (sub hd))).elim
    · exact ⟨inside a ha, fun y hy => rel y (sub (lt_of_le_of_lt hy hsmall)) a ha⟩
  have same (i : ℕ) : dist (node n i) (node n i) < δ := by simp [hδ]
  have fwd {i : ℕ} (hi : i < n) : dist (node n (i+1)) (node n i) < δ := by
    rw [node_step hn hi]
    exact hsmall
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro i j k hj hk
    exact gate (point n i j k) (point n i (j+1) k) (point n i j (k+1))
      (point n i (j+1) (k+1)) (max_lt (same i) (max_lt (fwd hj) (same k)))
      (max_lt (same i) (max_lt (same j) (fwd hk))) (max_lt (same i) (max_lt (fwd hj) (fwd hk)))
  · intro i j k hi hk
    exact gate (point n i j k) (point n (i+1) j k) (point n i j (k+1))
      (point n (i+1) j (k+1)) (max_lt (fwd hi) (max_lt (same j) (same k)))
      (max_lt (same i) (max_lt (same j) (fwd hk))) (max_lt (fwd hi) (max_lt (same j) (fwd hk)))
  · intro i j k hi hj
    exact gate (point n i j k) (point n (i+1) j k) (point n i (j+1) k)
      (point n (i+1) (j+1) k) (max_lt (fwd hi) (max_lt (same j) (same k)))
      (max_lt (same i) (max_lt (fwd hj) (same k))) (max_lt (fwd hi) (max_lt (fwd hj) (same k)))

end Local

/-- The end terms survive summation of the weighted divergence. -/
private theorem telescope {Q : Value → Value → Prop} (hn : 0 < n) (hm : Mesh G Q n)
    (L : Value → ℝ) :
    total (fun a b => L b - L a) G n = weight L G n 1 - weight L G n 0 := by
  let X := weighted L G n (F₁ G n)
  let Y := weighted L G n (F₂ G n)
  let Z := weighted L G n (F₃ G n)
  have hx : (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, d₁ X i j k) =
      weight L G n 1 - weight L G n 0 := by
    have ht := sum_range_sub (fun i => ∑ j ∈ range n, ∑ k ∈ range n, X i j k) n
    simpa only [d₁, X, weighted, F₁, front, sample, point, weight, node_zero, node_last hn,
      sum_sub_distrib] using ht
  have hy : (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, d₂ Y i j k) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    have zero (j : ℕ) (hj : node n j = 0 ∨ node n j = 1) : Y i j k = 0 := by
      have hf : F₂ G n i j k = 0 := by
        by_contra hc
        have h := (hm.second i j k (mem_range.mp hi) (mem_range.mp hk) hc).1
        exact hj.elim h.2.1 h.2.2.1
      simp [Y, weighted, hf]
    change (∑ j ∈ range n, (Y i (j+1) k - Y i j k)) = 0
    rw [sum_range_sub (fun j => Y i j k), zero n (.inr (node_last hn)),
      zero 0 (.inl (node_zero n)), sub_self]
  have hz : (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n, d₃ Z i j k) = 0 := by
    refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
    have zero (k : ℕ) (hk : node n k = 0 ∨ node n k = 1) : Z i j k = 0 := by
      have hf : F₃ G n i j k = 0 := by
        by_contra hc
        have h := (hm.third i j k (mem_range.mp hi) (mem_range.mp hj) hc).1
        exact hk.elim h.2.2.2.1 h.2.2.2.2
      simp [Z, weighted, hf]
    change (∑ k ∈ range n, (Z i j (k+1) - Z i j k)) = 0
    rw [sum_range_sub (Z i j), zero n (.inr (node_last hn)), zero 0 (.inl (node_zero n)), sub_self]
  unfold total
  simp only [product_rule, sum_add_distrib, sum_sub_distrib]
  exact (congrArg₂ (· + ·) (congrArg₂ (· - ·) hx hy) hz).trans (by simp only [sub_zero, add_zero])

private theorem flux_integer (a b c d : Value) : ∃ m : ℤ, flux a b c d = (m : ℝ) := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp
    ((exp_faceChange a.1 b.1 c.1 d.1).trans Circle.exp_zero.symm)
  exact ⟨m, (div_eq_iff two_pi_pos.ne').mpr (by simpa only [zero_add] using hm)⟩

/-- A lattice error on the first edge stays in the lattice after
multiplication by the opposite face flux. Zero faces require no lift. -/
private theorem flux_mul_mem (K : AddSubgroup ℝ) {x : ℝ} {a b c d : Value}
    (hx : flux a b c d ≠ 0 → x ∈ K) : x * flux a b c d ∈ K := by
  by_cases hc : flux a b c d = 0
  · rw [hc, mul_zero]
    exact K.zero_mem
  obtain ⟨m,hm⟩ := flux_integer a b c d
  rw [hm, mul_comm, ← zsmul_eq_mul]
  exact K.zsmul_mem (hx hc) m

private def Defect (K : AddSubgroup ℝ) (L : Value → ℝ) (a b : Value) : Prop :=
  step a b - (L b - L a) ∈ K

private theorem entry_sub (S T : Value → Value → ℝ) (G : Cube → Value) (n i j k : ℕ) :
    entry S G n i j k - entry T G n i j k = entry (fun a b => S a b - T a b) G n i j k := by
  simp only [entry, form]
  ring

/-- The shared comparison handles both a real lift and a lift modulo integers. -/
private theorem compare_index {K : AddSubgroup ℝ} {L : Value → ℝ}
    (hn : 0 < n) (hm : Mesh G (Defect K L) n) :
    index G n - (weight L G n 1 - weight L G n 0) ∈ K := by
  rw [← telescope hn hm L]
  simp only [index, total, ← sum_sub_distrib]
  refine K.sum_mem fun i hi => K.sum_mem fun j hj => K.sum_mem fun k hk => ?_
  rw [entry_sub]
  simp only [entry, form]
  have same (s : ℕ) : dist (node n s) (node n s) ≤ 1 / (n : ℝ) := by
    rw [dist_self]
    positivity
  have back {s : ℕ} (h : s < n) : dist (node n s) (node n (s+1)) ≤ 1 / (n : ℝ) := by
    exact ((dist_comm _ _).trans (node_step hn h)).le
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hk' := mem_range.mp hk
  refine K.add_mem (K.sub_mem (flux_mul_mem K ?_) (flux_mul_mem K ?_)) (flux_mul_mem K ?_)
  · intro hc
    exact (hm.first (i+1) j k hj' hk' hc).2 (point n i j k)
      (max_le (back hi') (max_le (same j) (same k)))
  · intro hc
    exact (hm.second i (j+1) k hi' hk' hc).2 (point n i j k)
      (max_le (same i) (max_le (back hj') (same k)))
  · intro hc
    exact (hm.third i j (k+1) hi' hj' hc).2 (point n i j k)
      (max_le (same i) (max_le (same j) (back hk')))

private abbrev integers : AddSubgroup ℝ := AddSubgroup.zmultiples (1 : ℝ)
private def phase (a : Value) : ℝ := Complex.arg a.2 / (2 * π)

private theorem phase_step {a b : Value} (ha : a.2 ≠ 0) (hb : b.2 ≠ 0) :
    Defect integers phase a b := by
  have h : Circle.exp (delta a.2 b.2) = Circle.exp (Complex.arg b.2 - Complex.arg a.2) := by
    simp only [delta, Circle.exp_arg, Circle.exp_sub, AlignedIncidence.bearing]
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  unfold Defect phase step
  rw [if_neg (not_or.mpr ⟨ha,hb⟩)]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩
  rw [zsmul_eq_mul, mul_one, ← sub_div, ← sub_div]
  apply (eq_div_iff two_pi_pos.ne').mpr
  linarith only [hm]

private theorem phase_flip {a b : Value} (ha : a.2 ≠ 0) (hb : b.2 = -a.2) :
    phase b - phase a - 1 / 2 ∈ integers := by
  have rad (z : ℂ) : (‖z‖ : ℂ) * (Circle.exp (Complex.arg z) : ℂ) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  have h : Circle.exp (Complex.arg b.2) = Circle.exp (Complex.arg a.2 + π) := by
    rw [hb, Circle.exp_add, mul_comm]
    apply Circle.ext
    rw [Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I, neg_one_mul]
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha))
    rw [mul_neg, rad]
    simpa only [norm_neg] using rad (-a.2)
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp h
  have hhalf : (1 : ℝ) / 2 = π / (2 * π) := (eq_div_iff two_pi_pos.ne').mpr (by ring)
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m, ?_⟩
  unfold phase
  rw [zsmul_eq_mul, mul_one, hhalf, ← sub_div, ← sub_div]
  apply (eq_div_iff two_pi_pos.ne').mpr
  linarith only [hm]

private theorem weight_flip {Q : Value → Value → Prop} (hm : Mesh G Q n)
    (same : ∀ j k : I, (G (1,j,k)).1 = (G (0,j,k)).1)
    (flip : ∀ j k : I, (G (1,j,k)).2 = -(G (0,j,k)).2) :
    weight phase G n 1 - weight phase G n 0 - (1/2) * weight (fun _ => 1) G n 0 ∈ integers := by
  simp only [weight, mul_sum, ← sum_sub_distrib]
  refine integers.sum_mem fun j hj => integers.sum_mem fun k hk => ?_
  let a := G (0,node n j,node n k)
  let b := G (1,node n j,node n k)
  change phase b * front G n 1 j k - phase a * front G n 0 j k -
    1/2 * (1 * front G n 0 j k) ∈ integers
  have eq : front G n 1 j k = front G n 0 j k := by simp only [front, flux, same]
  rw [eq, one_mul, ← sub_mul, ← sub_mul]
  unfold front
  apply flux_mul_mem
  intro hc
  have hc' : F₁ G n 0 j k ≠ 0 := by
    simpa only [F₁, node_zero, front] using hc
  have ha : a.2 ≠ 0 := by
    simpa only [a, point, node_zero] using
      (hm.first 0 j k (mem_range.mp hj) (mem_range.mp hk) hc').1.1
  exact phase_flip ha (flip _ _)

end Parity

open Parity

/-- A potential defined locally along the zero locus computes the index
by the difference of the two end weights. -/
theorem exact_index {G : Cube → Value} (cg : Continuous G) (hs : Safe G) (L : Value → ℝ)
    (hl : ∀ x, (G x).1 = 0 → ∃ W : Set Cube, IsOpen W ∧ x ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, step (G a) (G b) = L (G b) - L (G a)) :
    ∀ᶠ n : ℕ in atTop, index G n = weight L G n 1 - weight L G n 0 := by
  have hq : ∀ x, (G x).1 = 0 → ∃ W : Set Cube, IsOpen W ∧ x ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, Defect ⊥ L (G a) (G b) := by
    intro x hx
    obtain ⟨W,ow,xw,hW⟩ := hl x hx
    exact ⟨W,ow,xw,fun a ha b hb =>
      AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr (hW a ha b hb))⟩
  filter_upwards [meshes cg hs _ hq] with n hn
  exact sub_eq_zero.mp (AddSubgroup.mem_bot.mp (compare_index hn.1 hn.2))

/-- Opposite test values at identical defect maps contribute half the
initial flux modulo whole turns. For initial flux −1 this is a half-integer. -/
theorem half_index {G : Cube → Value} (cg : Continuous G) (hs : Safe G)
    (same : ∀ j k : I, (G (1,j,k)).1 = (G (0,j,k)).1)
    (flip : ∀ j k : I, (G (1,j,k)).2 = -(G (0,j,k)).2)
    (hw : ∀ᶠ n : ℕ in atTop, weight (fun _ => 1) G n 0 = -1) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℤ, index G n = (m : ℝ) + 1/2 := by
  have hq : ∀ x, (G x).1 = 0 → ∃ W : Set Cube, IsOpen W ∧ x ∈ W ∧
      ∀ a ∈ W, ∀ b ∈ W, Defect integers phase (G a) (G b) := by
    intro x hx
    exact ⟨{y | (G y).2 ≠ 0}, isOpen_ne.preimage cg.snd, (hs x hx).1,
      fun _ ha _ hb => phase_step ha hb⟩
  filter_upwards [meshes cg hs _ hq, hw] with n hn hw'
  have h := integers.add_mem (compare_index hn.1 hn.2) (weight_flip hn.2 same flip)
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  rw [zsmul_eq_mul, mul_one, hw'] at hm
  refine ⟨m - 1, ?_⟩
  rw [Int.cast_sub, Int.cast_one]
  linarith only [hm]

end SquarePeg.TurnIndex
end
