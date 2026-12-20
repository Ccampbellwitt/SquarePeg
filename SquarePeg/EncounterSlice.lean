import SquarePeg.ContactPasting
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
A binary weight of a scalar level cannot be constant at zero over
one whole slice and at one over another. Only the fibers are compact.
-/
namespace SquarePeg.Encounter
open Set RelativePhase
open scoped Real unitInterval

private theorem turn {u : I → ℝ} (hu : Continuous u) (lo : u 0 = 0) (hi : u 1 = 1) :
    Essential {0,1} (fun t => Circle.exp (2*π*u t)) := by
  rintro ⟨l,hl,he,hz⟩
  let v := fun t => 2*π*u t - l t
  have hv : Continuous v := (continuous_const.mul hu).sub hl
  have h0 : v 0 = 0 := by simp [v,lo,hz 0 (by simp)]
  have h1 : v 1 = 2*π := by simp [v,hi,hz 1 (by simp)]
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:I)) (mem_univ 1)
    hv.continuousOn (show π ∈ Icc (v 0) (v 1) by
      rw [h0,h1]; constructor <;> linarith [Real.pi_pos])
  apply Circle.exp_pi_ne_one
  rw [← ht]
  unfold v
  rw [Circle.exp_sub,he,div_self']

variable {T : Type*} [MetricSpace T] [PreconnectedSpace T]

/-- At least one side of a closed bipartition of the middle level
meets every slice. The base need not be compact or path connected. -/
theorem slices {u : T × I → ℝ} (hu : Continuous u)
    (lo : ∀ x, u (x,0) = 0) (hi : ∀ x, u (x,1) = 1)
    {A B : Set (T × I)} (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (hc : ∀ p, u p = 1/2 → p ∈ A ∪ B) :
    (∀ x, ∃ t, (x,t) ∈ A) ∨ (∀ x, ∃ t, (x,t) ∈ B) := by
  by_contra! h
  obtain ⟨⟨a,xa⟩,⟨b,xb⟩⟩ := h
  have ne : a ≠ b := by
    rintro rfl
    obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:I)) (mem_univ 1)
      (hu.comp (continuous_const (y := a) |>.prodMk continuous_id)).continuousOn
      (show (1/2:ℝ) ∈ Icc (u (a,0)) (u (a,1)) by rw [lo,hi]; norm_num)
    exact (hc _ ht).elim (xa t) (xb t)
  have dis : Disjoint (A ∪ {p | p.1 = b}) (B ∪ {p | p.1 = a}) := by
    apply disjoint_left.mpr
    rintro ⟨x,t⟩ (p|p) (q|q)
    · exact disjoint_left.mp hd p q
    · change x = a at q; subst x; exact xa t p
    · change x = b at p; subst x; exact xb t q
    · exact ne ((show x = a from q).symm.trans p)
  obtain ⟨w,hA,hB,_⟩ := exists_continuous_zero_one_of_isClosed
    (ha.union (isClosed_eq continuous_fst continuous_const))
    (hb.union (isClosed_eq continuous_fst continuous_const)) dis
  let F := fun p => Circle.exp (2*π*w p*u p)
  let G := fun p => Circle.exp (2*π*w p*(u p-1))
  let H := fun p => if u p ≤ 1/2 then F p else G p
  have c : Continuous H := by
    refine continuous_if_le hu continuous_const
      (Circle.exp.continuous.comp ((continuous_const.mul w.continuous).mul hu)).continuousOn
      (Circle.exp.continuous.comp ((continuous_const.mul w.continuous).mul
        (hu.sub continuous_const))).continuousOn ?_
    intro p hp
    rcases hc p hp with k|k
    · simp [F,G,show w p = 0 from hA (.inl k)]
    · unfold F G
      rw [show w p = 1 from hB (.inl k), mul_one, mul_sub, mul_one, Circle.exp_sub,
        Circle.exp_two_pi, div_one]
  have hfix (x) (t : I) (ht : t ∈ ({0,1} : Set I)) : H (x,t) = 1 := by
    simp only [mem_insert_iff,mem_singleton_iff] at ht
    rcases ht with rfl|rfl <;> norm_num [H,F,G,lo,hi]
  have eh : Essential {0,1} (fun _ : I => (1 : Circle)) := by
    refine essential_homotopy (turn (u := fun t => u (a,t))
      (hu.comp (continuous_const.prodMk continuous_id)) (lo a) (hi a)) H c a b ?_ ?_ ?_
    · intro t
      have wt : w (a,t) = 1 := hB (.inr rfl)
      simp [H,F,G,wt,mul_sub,Circle.exp_sub,Circle.exp_two_pi]
    · intro t
      have wt : w (b,t) = 0 := hA (.inr rfl)
      simp [H,F,G,wt]
    · intro x t ht
      rw [hfix x t ht]
      simp only [mem_insert_iff,mem_singleton_iff] at ht
      rcases ht with rfl|rfl <;> simp [lo,hi,Circle.exp_two_pi]
  exact eh ⟨fun _ => 0,continuous_const,fun _ => Circle.exp_zero,fun _ _ => rfl⟩

end SquarePeg.Encounter
