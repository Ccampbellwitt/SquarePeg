import SquarePeg.MirrorCollections

/-!
# The common unit encounter with all the contacts

The same two missing corners determine the segment hits, the
reflection, the generalized circle of inversion, and the turn.
-/
noncomputable section
namespace SquarePeg.Mirror
open Set Real Encounter
open scoped unitInterval ComplexConjugate

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)} (d : F.Calibrated H)

def Marked (l : ℤ × ℤ) (x : d.readings.fiber l) :=
  F.Interlaced x.val.val.val ∧ F.TwoMarks x.val.val.val ∧
  ∃ u : F.relative x.val.val.val = 1, count l ≠ 0 ∧
    (reading d x.val u).Collections (count l)

theorem at_one (s : Second Γ H) {l : ℤ × ℤ} (x : d.readings.fiber l)
    (u : d.scale l x = 1) : Marked d l x := by
  obtain ⟨p,w⟩ := fixed_count x u
  exact ⟨d.actual s x.val,d.half_hits x (by
    change if 0 ≤ l.1 then d.scale l x ≤ 1 else 1 ≤ d.scale l x
    simp [u]),u,p,(reading d x.val u).collections w⟩

theorem reflected_leg {x : d.readings.band} {q r : ℝ} {j : ℤ}
    (u : F.relative x.val.val = 1) (h : (reading d x u).Reflected j q r) :
    Γ q ≠ Γ r ∧
      (Γ r - Γ (F.d x.val.val.1)) / (Γ (F.b x.val.val.1) - Γ (F.d x.val.val.1)) =
      Complex.I * F.R x.val *
      conj ((Γ q - Γ (F.d x.val.val.1)) / (Γ (F.b x.val.val.1) - Γ (F.d x.val.val.1))) := by
  refine ⟨?_,h.2.1⟩
  intro e
  apply (reading d x u).different h.1
  change F.shape x.val q = F.shape x.val r
  rw [Frame.shape,Frame.shape,e]

variable [CompactSpace K] [PreconnectedSpace ↥F.live]

theorem alternative (e : F.Ends H) (s : Second Γ H) :
    ∃ l : ℤ × ℤ, (∃ x, Marked d l x) ∧
      ((∀ ε > 0, ∃ x, d.size l x < ε ∧ Marked d l x) ∨
       ∃ S : Set ↥(d.readings.fiber l), IsCompact S ∧ IsConnected S ∧
         1 ∈ interior (d.scale l '' S)) := by
  obtain ⟨l,k⟩ := d.unit_alternative e s
  refine ⟨l,?_⟩
  rcases k with a|a
  · obtain ⟨x,h,_⟩ := a 1 one_pos
    refine ⟨⟨x,at_one d s x h⟩,Or.inl ?_⟩
    intro ε b
    obtain ⟨y,u,v,_⟩ := a ε b
    exact ⟨y,v,at_one d s y u⟩
  refine ⟨?_,Or.inr a⟩
  obtain ⟨S,_,_,q⟩ := a
  obtain ⟨x,_,u⟩ := interior_subset q
  exact ⟨x,at_one d s x u⟩

end SquarePeg.Mirror
