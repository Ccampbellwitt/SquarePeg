import SquarePeg.MirrorVector

/-!
# A lifted loop and its disjoint horizontal translates

Zero winding on nonzero translates follows from an extremum.
Simplicity of the lifted loop and disk extension are unnecessary.
-/
noncomputable section
namespace SquarePeg.Mirror
open Set Real AlignedIncidence
open scoped ComplexConjugate unitInterval

structure Loop where
  U : I → ℂ
  V : I → ℂ
  cu : Continuous U
  cv : Continuous V
  start : V 0 = U 1
  finish : V 1 = U 0

private theorem right_arg {u : I → ℂ} (c : Continuous u) (p : ∀ s, 0 < (u s).re) :
    change u = Complex.arg (u 1) - Complex.arg (u 0) := by
  have a : Continuous (fun s => Complex.arg (u s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_arg (Or.inl (p s) : u s ∈ Complex.slitPlane)).comp c.continuousAt
  exact Reads.eval ⟨a,fun _ => rfl⟩

private theorem left_arg {u : I → ℂ} (c : Continuous u) (p : ∀ s, (u s).re < 0) :
    change u = Complex.arg (-u 1) - Complex.arg (-u 0) := by
  have k : Clear u := ⟨c,fun s h => (p s).ne (by rw [h]; rfl)⟩
  exact k.neg.symm.trans (right_arg c.neg (fun s => by simp [p s]))

namespace Loop
variable (T : Loop)

def trace := range T.U ∪ range T.V
def total (q : ℂ) := around T.U q + around T.V q

theorem u (s) : T.U s ∈ T.trace := .inl ⟨s,rfl⟩
theorem v (s) : T.V s ∈ T.trace := .inr ⟨s,rfl⟩

theorem compact : IsCompact T.trace :=
  (isCompact_range T.cu).union (isCompact_range T.cv)

theorem connected : IsPreconnected T.trace :=
  (isPreconnected_range T.cu).union (T.U 1) (mem_range_self _) ⟨0,T.start⟩
    (isPreconnected_range T.cv)

theorem zero_left {q : ℂ} (e : ∀ z ∈ T.trace, q.re < z.re) : T.total q = 0 := by
  unfold total around
  rw [right_arg (T.cu.sub continuous_const) (fun s => by
        rw [Complex.sub_re]; exact sub_pos.mpr (e _ (T.u s))),
      right_arg (T.cv.sub continuous_const) (fun s => by
        rw [Complex.sub_re]; exact sub_pos.mpr (e _ (T.v s))),T.start,T.finish]
  ring

theorem zero_right {q : ℂ} (e : ∀ z ∈ T.trace, z.re < q.re) : T.total q = 0 := by
  unfold total around
  rw [left_arg (T.cu.sub continuous_const) (fun s => by
        rw [Complex.sub_re]; exact sub_neg.mpr (e _ (T.u s))),
      left_arg (T.cv.sub continuous_const) (fun s => by
        rw [Complex.sub_re]; exact sub_neg.mpr (e _ (T.v s))),T.start,T.finish]
  ring

def Apart (k : ℝ) := ∀ z ∈ T.trace, z + (k:ℂ) ∉ T.trace

theorem extremum (k : ℝ) (p : k ≠ 0) : ∃ w ∈ T.trace, T.total (w+k) = 0 := by
  rcases lt_or_gt_of_ne p with h|h
  · obtain ⟨w,m,g⟩ := T.compact.exists_isMinOn ⟨_,T.u 0⟩ Complex.continuous_re.continuousOn
    refine ⟨w,m,T.zero_left (fun z a => ?_)⟩
    rw [Complex.add_re,Complex.ofReal_re]
    exact (add_lt_of_neg_right w.re h).trans_le (g a)
  obtain ⟨w,m,g⟩ := T.compact.exists_isMaxOn ⟨_,T.u 0⟩ Complex.continuous_re.continuousOn
  refine ⟨w,m,T.zero_right (fun z a => ?_)⟩
  rw [Complex.add_re,Complex.ofReal_re]
  exact (g a).trans_lt (lt_add_of_pos_right _ h)

end Loop
end SquarePeg.Mirror
