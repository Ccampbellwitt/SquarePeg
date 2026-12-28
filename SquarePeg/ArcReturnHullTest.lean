import SquarePeg.ArcReturnThrough

/-! Compare through-chords with squares in a convex container. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O U V : ℂ} {K : Set ℂ}

theorem pos_in_container (c : Continuous γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (cv : Convex ℝ K) (sub : range γ ⊆ K)
    {Q : ℂ} (q : 0 < ρ Q) : Q ∈ interior K := by
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset ((isOpen_lt continuous_const cr).mem_nhds q)
  intro x hx
  change 0 < ρ x at hx
  have n (w : Circle) : x ≠ γ w := fun e => hx.ne' ((bd _).mpr ⟨_,e.symm⟩)
  obtain ⟨w,eq⟩ := direction_hit c pos bd hx (Circle.exp π * bearing (x-γ 1))
  obtain ⟨d,dp,id⟩ := beyond (n 1) (n w) ((div_eq_iff_eq_mul).mpr eq)
  have p : 0 < d := by linarith
  have r := cv.add_smul_sub_mem (sub (mem_range_self 1)) (sub (mem_range_self w))
    (show d⁻¹ ∈ Icc (0:ℝ) 1 from ⟨(inv_pos.mpr p).le,inv_le_one_of_one_le₀ dp.le⟩)
  rw [id,add_sub_cancel_left,Complex.real_smul,Complex.ofReal_inv,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel] at r
  exact r

def Fits (K : Set ℂ) (U V : ℂ) :=
  U ∈ K ∧ V ∈ K ∧ third U V ∈ K ∧ fourth U V ∈ K

theorem slide_square (cv : Convex ℝ K) (u : U ∈ K) (v : V ∈ K)
    (y : third U V ∈ interior K) (q : fourth U V ∈ interior K) :
    ∃ X Z, Fits (interior K) X Z ∧ dist X Z = dist U V := by
  let d := Complex.I*(V-U)
  let f := fun t : ℝ => (third U V + t • d,fourth U V + t • d)
  have cf : Continuous f := by unfold f; fun_prop
  have near : f 0 ∈ interior K ×ˢ interior K := by simpa [f] using And.intro y q
  obtain ⟨δ,p,sm⟩ := Metric.isOpen_iff.mp
    ((isOpen_interior.prod isOpen_interior).preimage cf) 0 near
  let t := min δ 1 / 2
  have tp : 0 < t := half_pos (lt_min p one_pos)
  have lt : t < min δ 1 := half_lt_self (lt_min p one_pos)
  have ts : t ∈ Ioc (0:ℝ) 1 := ⟨tp,(lt.trans_le (min_le_right _ _)).le⟩
  have hit : f t ∈ interior K ×ˢ interior K := by
    apply sm
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos tp]
    exact lt.trans_le (min_le_left _ _)
  have ux := cv.add_smul_sub_mem_interior u y ts
  have vx := cv.add_smul_sub_mem_interior v q ts
  rw [third,add_sub_cancel_left] at ux
  rw [fourth,add_sub_cancel_left] at vx
  refine ⟨U+t • d,V+t • d,⟨ux,vx,?_,?_⟩,dist_add_right _ _ _⟩
  · simpa only [third,add_sub_add_right_eq_sub,add_right_comm U (t • d)] using
      (show third U V + t • d ∈ interior K from hit.1)
  simpa only [fourth,add_sub_add_right_eq_sub,add_right_comm V (t • d)] using
    (show fourth U V + t • d ∈ interior K from hit.2)

theorem grow_square (f : Fits (interior K) U V) (e : U ≠ V) :
    ∃ X Z, Fits K X Z ∧ dist U V < dist X Z := by
  let g := fun t : ℝ => U + t • (V-U)
  have cg : Continuous g := by unfold g; fun_prop
  have eq : g 1 = V := by simp [g]
  have cy : Continuous fun t => third U (g t) :=
    continuous_const.add (continuous_const.mul (cg.sub continuous_const))
  have cq : Continuous fun t => fourth U (g t) :=
    cg.add (continuous_const.mul (cg.sub continuous_const))
  let S := g ⁻¹' interior K ∩ ((fun t => third U (g t)) ⁻¹' interior K ∩
    (fun t => fourth U (g t)) ⁻¹' interior K)
  have op : IsOpen S := (isOpen_interior.preimage cg).inter
    ((isOpen_interior.preimage cy).inter (isOpen_interior.preimage cq))
  have m : (1:ℝ) ∈ S := by simpa [S,eq] using f.2
  obtain ⟨δ,p,w⟩ := Metric.isOpen_iff.mp op 1 m
  let t := 1+δ/2
  have l : 1 < t := by unfold t; linarith
  have h : t ∈ S := by
    apply w
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (by linarith : 0 < t - 1)]
    unfold t
    linarith
  refine ⟨U,g t,⟨interior_subset f.1,interior_subset h.1,
    interior_subset h.2.1,interior_subset h.2.2⟩,?_⟩
  rw [dist_comm U V,dist_comm U (g t),dist_eq_norm,dist_eq_norm]
  unfold g
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)]
  exact lt_mul_of_one_lt_left (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm)) l

theorem hull_excess (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : Essential ∅ (test γ ρ (1/2))) (o : 0 < ρ O)
    (cv : Convex ℝ K) (sub : range γ ⊆ K) :
    ∃ p X Z, Through γ O p ∧ Fits K X Z ∧ chord γ p < dist X Z := by
  obtain ⟨p,u,i⟩ := through_inward c inj cr pos bd miss wrap o
  have ne : γ p.1 ≠ γ p.2 := by
    intro e
    have g := i.1
    rw [third,e,sub_self,mul_zero,add_zero,(bd _).mpr (mem_range_self _)] at g
    exact lt_irrefl _ g
  obtain ⟨A,B,j,w⟩ := slide_square cv (sub (mem_range_self p.1)) (sub (mem_range_self p.2))
    (pos_in_container c cr pos bd cv sub i.1) (pos_in_container c cr pos bd cv sub i.2.1)
  obtain ⟨X,Z,s,l⟩ := grow_square j (dist_pos.mp (w.symm ▸ (dist_pos.mpr ne) : 0 < dist A B))
  exact ⟨p,X,Z,u,s,w.symm.trans_lt l⟩

theorem square_of_chord_bound (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (cv : Convex ℝ K) (sub : range γ ⊆ K)
    {d : ℝ} (wide : ∀ p, Through γ O p → d ≤ chord γ p)
    (cap : ∀ X Z, Fits K X Z → dist X Z ≤ d) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨p,X,Z,u,h,v⟩ := hull_excess c inj cr pos bd miss (wrap miss) o cv sub
  exact (not_le.mpr v) ((cap X Z h).trans (wide p u))

theorem square_of_clearance (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) {r : ℝ} (clear : ∀ z, r ≤ ‖O - γ z‖)
    (cap : ∀ X Z, Fits (convexHull ℝ (range γ)) X Z → dist X Z ≤ 2*r) :
    Exchange.HasCenteredSquare (range γ) := by
  apply square_of_chord_bound c inj cr pos bd wrap o (convex_convexHull ℝ _)
    (subset_convexHull ℝ _) _ cap
  intro p u
  rw [through_length u]
  linarith [clear p.1,clear p.2]
end SquarePeg.ArcReturn
