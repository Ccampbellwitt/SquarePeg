import SquarePeg.PairedDepthsTipPath

/-! # Transfer a zero outer index to the rotated residual on both axes -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O E : ℂ} {d : Circle} {f g : ℝ → ℝ}
  {L a b S T : ℝ}

/-- The middle branch is principal at the right end of the record row.
The correction from the auxiliary lower test is essential on this row. -/
theorem field_record (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (w : IndexedLift (outerVector f g) L 0)
    (u : TipBranch (field ρ d E f g) L) (h : u.Principal (0,L))
    (hs : S ∈ Ioc 0 L) (r : RecordAt f S) (ht : T ∈ Ioo 0 S) (t : RecordAt g T) :
    u.Principal (S,T) := by
  obtain ⟨x,x0⟩ := TipBranch.normalized (lower_cont p) (lower_nonzero s p) p.size
  have ts : T ∈ Ioc 0 S := ⟨ht.1,ht.2.le⟩
  have tl : T ∈ Ioc 0 L := ⟨ht.1,ht.2.le.trans hs.2⟩
  have xu := principal_vertical x x0 (fun _ hy => lower_pos p hy.1 hy.1.le) tl
  have uu := principal_vertical u h (fun _ hy => (field_vertical s p hy).1) tl
  exact (rotatedBranch p w).split u x (I := Icc 0 S) isPreconnected_Icc
    (fun z => (z,T)) (continuous_id.prodMk continuous_const)
    (fun _ hz => row_mem hz ts hs) (record_row s p hs ts t)
    (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le)
    (rotated_vertical p w tl) uu xu (rotated_record p w hs r ht)
    (lower_record p x x0 hs r ⟨ht.1.le,ht.2.le⟩)

theorem principal_bottom (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (w : IndexedLift (outerVector f g) L 0)
    (u : TipBranch (field ρ d E f g) L) (h : u.Principal (0,L))
    (ha : a ∈ Ioc 0 L) : u.Principal (a,0) := by
  obtain ⟨S,hs,r⟩ := cone_record p.left p.cf p.size
  obtain ⟨T,ht,t⟩ := cone_record p.right p.cg (half_pos hs.1)
  have lt : T ∈ Ioo 0 S := ⟨ht.1,ht.2.trans_lt (half_lt_self hs.1)⟩
  have k := field_descend s p u hs r lt (field_record s p w u h hs r lt t)
  exact u.transport (I := Ioc 0 L) isPreconnected_Ioc (fun z => (z,0))
    (continuous_id.prodMk continuous_const) (fun _ hz => horizontal_mem hz)
    (fun _ hz => Complex.mem_slitPlane_iff.mpr (.inl (field_horizontal s p hz).1)) hs ha k

private theorem quadrant_arg {z : ℂ} (h : 0 < z.re ∧ z.im < 0) :
    Complex.arg z ∈ Ioo (-(π/2)) 0 :=
  ⟨(abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl h.1))).1,Complex.arg_neg_iff.mpr h.2⟩

theorem axis_lift (s : Setting γ ρ O) (p : Patch γ ρ d E f g L)
    (w : IndexedLift (outerVector f g) L 0) : Nonempty (AxisLift (field ρ d E f g) L) := by
  obtain ⟨u,h⟩ := TipBranch.normalized (field_cont s p) (field_nonzero s p) p.size
  refine ⟨⟨u.angle,u.cont,u.lift,?_,?_⟩⟩
  · intro y hy
    have e := principal_bottom s p w u h hy
    unfold TipBranch.Principal at e
    rw [e]
    exact quadrant_arg (field_horizontal s p hy)
  intro y hy
  have e := principal_vertical u h (fun _ hz => (field_vertical s p hz).1) hy
  unfold TipBranch.Principal at e
  rw [e]
  exact quadrant_arg (field_vertical s p hy)

end SquarePeg.ArcReturn.PairedDepths.Localization
end
