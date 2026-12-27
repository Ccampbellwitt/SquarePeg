import SquarePeg.CutAngles
import SquarePeg.DiskLabels

/-!
# Prediction hits and square extraction for a genuine minimizing cut

The hit belongs to the very same family as the two marked parents.
An endpoint in the closure of these hits supplies the sequence used
by the geometric obstruction. Neither connectedness nor the gap is
claimed to put an endpoint in the closure.
-/

noncomputable section
namespace SquarePeg.CutApplication
open Set Real Encounter SidePasting Mirror Transport AlignedIncidence
  SheetSeparation SignCrossingBridge DiskLabels CutLens CutFlatness CutAngles Exchange

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}
  {j : ℤ} {X Y Z : ℂ} {t : Triple}

def hits (A : Reading) (T : Set Triple) (X Y : ℂ) : Set ℂ :=
  (predPoint A '' T) ∩ {Z | Inside X Y Z}

theorem corners_of_parent (u : UnitPair A k b s d T) (ht : t ∈ T) :
    Corners (range A.γ) (predPoint A t) (A.γ t.2.2 - A.γ t.1) := by
  have e := (u.parents.2 t ht).2.1
  have ei : Complex.I * (A.γ t.2.2 - A.γ t.1) = A.γ t.2.2 - A.γ t.2.1 := by
    rw [← neg_sub (A.γ t.1),mul_neg,← e, neg_sub]
  unfold Corners predPoint
  rw [ei]
  exact ⟨⟨t.2.1,by abel⟩,⟨t.1,by abel⟩,⟨t.2.2,by abel⟩⟩

theorem parent_diagonal (u : UnitPair A k b s d T) (ht : t ∈ T) :
    ‖predPoint A t - A.γ t.2.2‖ = √2 * legLength A.γ t := by
  rw [predPoint,show A.γ t.1 + A.γ t.2.1 - A.γ t.2.2 - A.γ t.2.2 =
    A.γ t.1 - A.γ t.2.2 + (A.γ t.2.1 - A.γ t.2.2) by abel,(u.parents.2 t ht).2.1]
  exact diagonal _

theorem hit_norm (m : Minimum A k j X Y) (hz : Inside X Y Z) : ‖Z‖ < 1 := by
  obtain ⟨_,hs⟩ := chord_bounds m.left.1.2 m.right.1.2 (inside_segment hz)
  obtain ⟨r,hr,rfl⟩ := hz
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1] at hs
  have h := mul_pos (mul_pos hr.1 m.dist_pos) (sub_pos.mpr (mul_lt_of_lt_one_left m.dist_pos hr.2))
  linarith only [h,hs,sq_nonneg (1 - ‖X + (r : ℂ) * (Y-X)‖)]

theorem hit_leg (m : Minimum A k j X Y) (u : UnitPair A k b s d T)
    (ht : t ∈ T) (hz : Inside X Y (predPoint A t)) :
    √2 * legLength A.γ t < 1 + ‖A.γ t.2.2‖ := by
  rw [← parent_diagonal u ht]
  exact (norm_sub_le _ _).trans_lt (add_lt_add_right (hit_norm m hz) _)

theorem hit_near (m : Minimum A k j X Y) (hz : Inside X Y Z) :
    ∃ W ∈ range A.γ, ‖Z-W‖ ≤ ‖Y-X‖ / 2 := by
  rcases le_or_gt ‖Z-X‖ (‖Y-X‖ / 2) with h|h
  · exact ⟨X,m.left.1.1,h⟩
  · exact ⟨Y,m.right.1.1,by linarith [(chord_bounds m.left.1.2 m.right.1.2
      (inside_segment hz)).1]⟩

theorem approaches (u : UnitPair A k b s d T) (hX : X ∈ range A.γ)
    (h : X ∈ closure (hits A T X Y)) : Approaches (range A.γ) X Y := by
  obtain ⟨z,hz,lim⟩ := mem_closure_iff_seq_limit.mp h
  have c (n : ℕ) : ∃ v, Corners (range A.γ) (z n) v := by
    obtain ⟨t,ht,he⟩ := (hz n).1
    rw [← he]
    exact ⟨_,corners_of_parent u ht⟩
  refine ⟨z,fun n => (c n).choose,lim,fun n =>
    ⟨(c n).choose_spec,inside_segment (hz n).2,?_⟩⟩
  have hp := (PredictionCrossing.prediction_image u).2.1 _ (hz n).1
  intro e
  rw [e,(k.boundary X).mpr hX] at hp
  exact lt_irrefl _ hp

theorem hits_symm (A : Reading) (T : Set Triple) (X Y : ℂ) :
    hits A T X Y = hits A T Y X := by
  have aux {U V W : ℂ} (h : Inside U V W) : Inside V U W := by
    obtain ⟨r,hr,rfl⟩ := h
    refine ⟨1-r,⟨by linarith [hr.2],by linarith [hr.1]⟩,?_⟩
    push_cast
    ring
  ext Z
  exact ⟨fun h => ⟨h.1,aux h.2⟩, fun h => ⟨h.1,aux h.2⟩⟩

/-- Either the unoriented tangent criterion or the interior two-cone
criterion suffices. -/
def Regular (G : Set ℂ) (Z : ℂ) : Prop :=
  HasTangent G Z ∨ (‖Z‖ < 1 ∧ TwoCones G Z)

theorem endpoint (u : UnitPair A k b s d T)
    (hX : X ∈ window A) (hY : Y ∈ window A) (hd : 0 < ‖Y-X‖) (hs : ‖Y-X‖ ≤ 1)
    (hl : EmptyLens (range A.γ) X Y)
    (h : X ∈ closure (hits A T X Y)) (hr : Regular (range A.γ) X) :
    HasCenteredSquare (range A.γ) := by
  have hc := RhoAlphaConstruction.isCompact_range A.cg u.calibrated.periodic A.inj
  have ha := approaches u hX.1 h
  rcases hr with r | ⟨hn,r⟩
  · exact square_of_tangent_approach hc hX.1 hX.2 hY.2 hd hs hl ha r
  · exact square_of_two_cones hc hX.1 hn hd hl ha r

theorem square_of_endpoint (m : Minimum A k j X Y) (u : UnitPair A k b s d T)
    (h : (X ∈ closure (hits A T X Y) ∧ Regular (range A.γ) X) ∨
      (Y ∈ closure (hits A T X Y) ∧ Regular (range A.γ) Y)) :
    HasCenteredSquare (range A.γ) := by
  rcases h with ⟨h,r⟩|⟨h,r⟩
  · exact endpoint u m.left.1 m.right.1 m.dist_pos (m.short u) (m.lens u) h r
  · rw [hits_symm] at h
    refine endpoint u m.right.1 m.left.1 ?_ ?_ ?_ h r
    · rw [norm_sub_rev]; exact m.dist_pos
    · rw [norm_sub_rev]; exact m.short u
    · intro W hw hn hv hu
      rw [norm_sub_rev X Y] at hv hu
      exact m.lens u W hw hn hu hv

theorem exists_hit (u : UnitPair A k b s d T) :
    ∃ (j : ℤ) (X Y : ℂ) (t : Triple), Minimum A k j X Y ∧ t ∈ T ∧
      Inside X Y (predPoint A t) ∧ ‖predPoint A t‖ < 1 ∧
      √2 * legLength A.γ t < 1 + ‖A.γ t.2.2‖ ∧
      ∃ W ∈ range A.γ, ‖predPoint A t-W‖ ≤ ‖Y-X‖ / 2 := by
  obtain ⟨j,X,Y,m,_,_,t,ht,hz⟩ := exists_forced_cut u
  exact ⟨j,X,Y,t,m,ht,hz,hit_norm m hz,hit_leg m u ht hz,hit_near m hz⟩

private theorem compact_segment (X Y : ℂ) : IsCompact (segment ℝ X Y) := by
  rw [segment_eq_image']
  exact isCompact_Icc.image (by fun_prop)

/-- Under the endpoint tests, the entire hit set of a square-free
curve is uniformly separated from the boundary. The family itself need
not be closed. -/
theorem clearance_floor (m : Minimum A k j X Y) (u : UnitPair A k b s d T)
    (hx : Regular (range A.γ) X) (hy : Regular (range A.γ) Y)
    (hno : ¬ HasCenteredSquare (range A.γ)) :
    ∃ ε > (0:ℝ), ∀ Z ∈ hits A T X Y, ∀ W ∈ range A.γ, ε ≤ ‖Z-W‖ := by
  let H := closure (hits A T X Y)
  have sub : H ⊆ segment ℝ X Y :=
    closure_minimal (fun _ h => inside_segment h.2) (compact_segment X Y).isClosed
  have disj : ∀ Z ∈ H, Z ∉ range A.γ := by
    intro Z hz hw
    have h := sub hz
    rw [segment_eq_image'] at h
    obtain ⟨t,ht,rfl⟩ := h
    rcases ht.1.eq_or_lt with e|h₀
    · subst t
      simp only [zero_smul,add_zero] at hz
      exact hno (square_of_endpoint m u (Or.inl ⟨hz,hx⟩))
    rcases ht.2.eq_or_lt with e|h₁
    · subst t
      change X + (1:ℝ) • (Y - X) ∈ H at hz
      rw [one_smul, show X + (Y - X) = Y by abel] at hz
      exact hno (square_of_endpoint m u (Or.inr ⟨hz,hy⟩))
    exact m.clear u _ ⟨t,⟨h₀,h₁⟩,by simp only [Complex.real_smul]⟩ hw
  have ch : IsCompact H := (compact_segment X Y).of_isClosed_subset isClosed_closure sub
  have cg := RhoAlphaConstruction.isCompact_range A.cg u.calibrated.periodic A.inj
  obtain ⟨t,ht,hz⟩ := (m.forced u).2.2.2
  have ne : H.Nonempty := ⟨predPoint A t,subset_closure ⟨⟨t,ht,rfl⟩,hz⟩⟩
  obtain ⟨W,hW,Z,hZ,hmin⟩ := DiskLabels.min_pair cg ch ⟨X,m.left.1.1⟩ ne
  have neq : Z ≠ W := fun e => disj Z hZ (e.symm ▸ hW)
  exact ⟨‖Z-W‖,norm_pos_iff.mpr (sub_ne_zero.mpr neq),
    fun V hv U hu => hmin U hu V (subset_closure hv)⟩

end SquarePeg.CutApplication
end
