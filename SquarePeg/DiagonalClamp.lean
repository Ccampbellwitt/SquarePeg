import SquarePeg.DiagonalWindow

/-!
# Two lifted parents at the same physical diagonal mark

A long B-to-C gap means b tends to a−1 while c,d tend to a.
The mark at z is tested independently at z and z−1. All signs
are for the same continuous chart and the same integer n.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ} {k : Chart γ}
  {b c d : T → ℝ} {p : T → ℂ} {n : ℤ}
  {f g : ℕ → T} {A H v z : ℝ}

structure LongBC (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ)
    (n : ℤ) (f : ℕ → T) (A v : ℝ) : Prop where
  atB : Tendsto (b ∘ f) atTop (𝓝 (A-1))
  atC : Tendsto (c ∘ f) atTop (𝓝 A)
  atD : Tendsto (d ∘ f) atTop (𝓝 A)
  limit : Tendsto (phase k b c d p n ∘ f) atTop (𝓝 v)

namespace ZeroSum
variable (a : ZeroSum k b c d p n)

theorem remote (e : LongBC k b c d p n f A v) (hz : z ∈ Ioo (A-1) A) :
    Tendsto (a.window.read z ∘ f) atTop (𝓝 (-v)) := by
  have cp : Tendsto (p ∘ f) atTop (𝓝 (γ A)) := by
    have eq : p ∘ f = fun j => γ (b (f j)) + γ (c (f j)) - γ (d (f j)) := by
      funext j
      rw [Function.comp_apply,a.B _,a.D _]
      ring
    rw [eq]
    have cb := (a.cg.tendsto _).comp e.atB
    rw [a.per.sub_eq] at cb
    have u := a.cg.tendsto A
    simpa only [add_sub_cancel_right] using (cb.add (u.comp e.atC)).sub (u.comp e.atD)
  have ne := a.toFrame.sep hz.2 (by linarith [hz.1])
  have pp := k.at_remote cp (fun _ => a.mem _) (Eventually.of_forall (fun _ => a.off _ _)) ne
  have gc := (a.cg.tendsto A).comp e.atD
  have ep : ∀ᶠ j in atTop, γ z ≠ (γ ∘ (d ∘ f)) j :=
    (gc.eventually (isOpen_ne.mem_nhds ne.symm)).mono (fun _ h => Ne.symm h)
  have qq := k.at_remote gc (fun _ => k.boundary _) ep ne
  have t := (pp.sub qq).sub e.limit
  rw [sub_self,zero_sub] at t
  apply t.congr'
  filter_upwards [e.atB.eventually (gt_mem_nhds hz.1),e.atC.eventually (lt_mem_nhds hz.2)]
    with j l h
  exact (a.window.read_mid (t := f j)
    (show z ∈ Icc (b (f j)) (c (f j)) from ⟨le_of_lt l,le_of_lt h⟩)).symm

theorem low_end (e : LongBC k b c d p n f A 0) (lt : z < A) (ne : z ≠ A-1) :
    ∃ t, -1/2 < a.window.read z t := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨j,hj⟩ := (e.atB.eventually (lt_mem_nhds h)).exists
    refine ⟨f j,?_⟩
    rw [a.window.read_left (show z ≤ b (f j) from le_of_lt hj)]
    change -1/2 < mark k b c d p n (f j) (b (f j))
    rw [a.left]
    norm_num
  obtain ⟨j,hj⟩ := ((a.remote e ⟨h,lt⟩).eventually
    (lt_mem_nhds (show (-1/2:ℝ) < -0 by norm_num))).exists
  exact ⟨f j,hj⟩

theorem high_end (e : LongBC k b c d p n g H 1) (lt : H-1 < z) (ne : z ≠ H) :
    ∃ t, a.window.read z t < -1/2 := by
  rcases lt_or_gt_of_ne ne with h|h
  · obtain ⟨j,hj⟩ := ((a.remote e ⟨lt,h⟩).eventually
      (gt_mem_nhds (show (-1:ℝ) < -1/2 by norm_num))).exists
    exact ⟨g j,hj⟩
  obtain ⟨j,hj⟩ := (e.atC.eventually (gt_mem_nhds h)).exists
  refine ⟨g j,?_⟩
  rw [a.window.read_right (show c (g j) ≤ z from le_of_lt hj)]
  change mark k b c d p n (g j) (c (g j)) < -1/2
  rw [a.right]
  norm_num

include a in
/-- The prescribed real lift itself is hit. It need not be a support. -/
theorem contact [PreconnectedSpace T]
    (e : LongBC k b c d p n f A 0) (e' : LongBC k b c d p n g H 1)
    (hz : z ∈ Ioo (H-1) A) (ne : z ≠ A-1) (ne' : z ≠ H) :
    ∃ t, z ∈ Ioo (b t) (c t) ∧ mark k b c d p n t z = -1/2 ∧
      ∃ r : ℝ, r ∈ Ioo 0 1 ∧ γ z = p t + (r:ℂ)*(γ (d t)-p t) := by
  obtain ⟨i,hi⟩ := a.low_end e hz.2 ne
  obtain ⟨j,hj⟩ := a.high_end e' hz.1 ne'
  obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ j) (mem_univ i)
    (a.window.continuous_read z).continuousOn
    (show (-1/2:ℝ) ∈ Icc (a.window.read z j) (a.window.read z i) from ⟨hj.le,hi.le⟩)
  have h : z ∈ Ioo (b t) (c t) := by
    constructor
    · by_contra! h
      rw [a.window.read_left h] at ht
      change mark k b c d p n t (b t) = -1/2 at ht
      linarith [a.left t]
    · by_contra! h
      rw [a.window.read_right h] at ht
      change mark k b c d p n t (c t) = -1/2 at ht
      linarith [a.right t]
  have cl := Ioo_subset_Icc_self h
  rw [a.window.read_mid cl] at ht
  exact ⟨t,h,ht,half_segment (a.away t z cl) (a.off _ _)
    (a.window.lift t z cl) (Or.inr ht)⟩

include a in
/-- At each intermediate mark there are two distinct lifted parents.
For the first, all three genuine vertices occur strictly before z in
the period (z−1,z). For the second they occur in (z,z+1). -/
theorem two_parents [PreconnectedSpace T]
    (e : LongBC k b c d p n f A 0) (e' : LongBC k b c d p n g H 1)
    (span : A-H ≤ 1) (hz : z ∈ Ioo H A) :
    ∃ s t, s ≠ t ∧
      (z-1 < c s ∧ c s < d s ∧ d s < b s+1 ∧ b s+1 < z) ∧
      (z < c t ∧ c t < d t ∧ d t < b t+1 ∧ b t+1 < z+1) ∧
      mark k b c d p n s (z-1) = -1/2 ∧ mark k b c d p n t z = -1/2 ∧
      (∃ r : ℝ, r ∈ Ioo 0 1 ∧ γ z = p s + (r:ℂ)*(γ (d s)-p s)) ∧
       ∃ r : ℝ, r ∈ Ioo 0 1 ∧ γ z = p t + (r:ℂ)*(γ (d t)-p t) := by
  obtain ⟨s,hs,ms,cs⟩ := a.contact e e' (z := z-1)
    ⟨by linarith [hz.1],by linarith [hz.2]⟩ (by linarith [hz.2]) (by linarith [hz.2])
  obtain ⟨t,ht,mt,ct⟩ := a.contact e e' (z := z)
    ⟨by linarith [hz.1],hz.2⟩ (by linarith [hz.1]) hz.1.ne'
  rw [a.per.sub_eq] at cs
  refine ⟨s,t,?_,⟨hs.2,(a.ord s).2.1,(a.ord s).2.2,by linarith [hs.1]⟩,
    ⟨ht.2,(a.ord t).2.1,(a.ord t).2.2,by linarith [ht.1]⟩,ms,mt,cs,ct⟩
  intro eq
  subst t
  linarith [hs.1,ht.2,(a.ord s).2.1,(a.ord s).2.2]

end ZeroSum
end SquarePeg.Hull
