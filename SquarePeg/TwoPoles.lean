import SquarePeg.AcutePin

/-!
# Opposite 45-degree contractions

If the two limiting poles both obstruct an interior comparison,
the compositions contract onto the two missing vertices. A disjoint
translate of the open set forces those vertices onto its frontier.
The open-set argument requires no smoothness or Jordan theorem.
-/

noncomputable section
namespace SquarePeg.TwoPoles
open Set Exchange AcutePin
open Complex (I)

variable {Ω : Set ℂ} {X Y Z : ℂ}

/-- Invariance by a homothety puts its fixed point in the closure. -/
theorem half_mem (c : IsCompact (closure Ω)) (ne : Ω.Nonempty)
    (h : MapsTo (fun z => (z+Z)/2) Ω Ω) : Z ∈ closure Ω := by
  obtain ⟨x,hx,m⟩ := c.exists_isMinOn ne.closure
    (f := fun z => ‖z-Z‖) (by fun_prop)
  have a : ‖x-Z‖ ≤ ‖(x+Z)/2-Z‖ := m (h.closure (by fun_prop) hx)
  rw [show (x+Z)/2-Z = (x-Z)/2 by ring,norm_div] at a
  norm_num at a
  have e : x = Z := sub_eq_zero.mp (norm_eq_zero.mp
    (by linarith [norm_nonneg (x-Z)]))
  exact e ▸ hx

theorem compose (X Y z : ℂ) :
    other X (AcutePin.midpoint Y z) = (z+adj X Y)/2 ∧
    AcutePin.midpoint Y (other X z) = (z+dia X Y)/2 := by
  unfold other AcutePin.midpoint dia adj
  constructor
  · linear_combination -(z-Y)/4 * Complex.I_sq
  linear_combination -(z-X)/4 * Complex.I_sq

theorem cleared_translate (op : IsOpen Ω)
    (g : MapsTo (AcutePin.midpoint Y) Ω Ω)
    (sep : ∀ z ∈ Ω, AcutePin.midpoint X z ∉ Ω) :
    MapsTo (fun z => z+I*(X-Y)) (closure Ω) Ωᶜ := by
  have a : MapsTo (fun z => z+I*(X-Y)) Ω Ωᶜ := by
    intro z hz h
    apply sep _ h
    rw [show AcutePin.midpoint X (z+I*(X-Y)) = AcutePin.midpoint Y z by
      unfold AcutePin.midpoint
      linear_combination (X-Y)/2 * Complex.I_sq]
    exact g hz
  have m := a.closure (by fun_prop)
  rwa [op.isClosed_compl.closure_eq] at m

/-- The two distinguished points X,Y are vertices of this square.
Their equality is excluded using only the second containment. -/
theorem pin_square (op : IsOpen Ω) (c : IsCompact (closure Ω)) (ne : Ω.Nonempty)
    (x : X ∈ frontier Ω) (y : Y ∈ frontier Ω)
    (f : MapsTo (other X) Ω Ω)
    (g : MapsTo (AcutePin.midpoint Y) Ω Ω)
    (sep : ∀ z ∈ Ω, AcutePin.midpoint X z ∉ Ω) :
    HasCenteredSquare (frontier Ω) := by
  have off : Y ≠ X := by
    rintro rfl
    obtain ⟨p,hp⟩ := ne
    exact sep _ hp (g hp)
  have u : adj X Y ∈ closure Ω := by
    apply half_mem c ne
    intro z hz
    dsimp only
    rw [← (compose X Y z).1]
    exact f (g hz)
  have v : dia X Y ∈ closure Ω := by
    apply half_mem c ne
    intro z hz
    dsimp only
    rw [← (compose X Y z).2]
    exact g (f hz)
  have tr := cleared_translate op g sep
  refine square x y ?_ ?_ off
  · rw [frontier,op.interior_eq]
    exact ⟨v,by rw [dia_eq]; exact tr y.1⟩
  rw [frontier,op.interior_eq]
  exact ⟨u,by rw [adj_eq]; exact tr x.1⟩

theorem inward {f g : ℂ → ℂ} (op : IsOpen Ω)
    (reg : interior (closure Ω) = Ω) (cont : Continuous g)
    (inv : Function.LeftInverse g f) (inv' : Function.RightInverse g f)
    (h : ∀ z ∈ Ω, f z ∈ closure Ω) : MapsTo f Ω Ω := by
  have small : g ⁻¹' Ω ⊆ closure Ω := by
    intro x hx
    rw [← inv' x]
    exact h _ hx
  intro x hx
  have m : f x ∈ interior (closure Ω) :=
    interior_maximal small (op.preimage cont) (show g (f x) ∈ Ω by rwa [inv x])
  rwa [reg] at m

/-- In the second alternative the copy centered at the reflected
pole has the opposite angle in the original plane. -/
theorem comparison (op : IsOpen Ω) (reg : interior (closure Ω) = Ω)
    (c : IsCompact (closure Ω)) (ne : Ω.Nonempty)
    (x : X ∈ frontier Ω) (y : Y ∈ frontier Ω)
    (miss : ¬ HasCenteredSquare (frontier Ω)) :
    (∃ z ∈ Ω, other X z ∉ closure Ω) ∨
    (∃ z ∈ Ω, AcutePin.midpoint Y z ∉ closure Ω) ∨
    (∃ z ∈ Ω, AcutePin.midpoint X z ∈ Ω) := by
  by_contra! h
  apply miss
  refine pin_square op c ne x y ?_ ?_ h.2.2
  · refine inward (g := fun z => X+(1+I)*(z-X)) op reg (by fun_prop) ?_ ?_ h.1
    · intro z
      unfold other
      linear_combination -(z-X)/2*Complex.I_sq
    intro z
    unfold other
    linear_combination -(z-X)/2*Complex.I_sq
  exact inward op reg (by unfold dia; fun_prop)
    (dia_midpoint Y) (midpoint_dia Y) h.2.1

/-- An angle lift separates each point from its negative quarter
turn. It cannot be strictly increasing or strictly decreasing around
an entire four-cycle. -/
theorem escape (op : IsOpen Ω) (reg : interior (closure Ω) = Ω)
    (conn : IsConnected Ω) {χ : ℂ → ℝ} (cont : ContinuousOn χ Ω)
    (angle : ∀ z ∈ Ω, adj X z ∈ Ω → χ (adj X z) ≠ χ z) :
    ∃ z ∈ Ω, adj X z ∉ closure Ω := by
  by_contra! h
  have back : Function.LeftInverse (fromC X) (adj X) := by
    intro z
    unfold fromC adj
    linear_combination -(z-X)*Complex.I_sq
  have a : MapsTo (adj X) Ω Ω :=
    inward op reg (by unfold fromC; fun_prop) back
      (fun z => (fromC_identity X z).1) h
  let d (z : ℂ) := χ (adj X z) - χ z
  have cd : ContinuousOn d Ω := (cont.comp (by unfold adj; fun_prop) a).sub cont
  have no (x y : ℂ) (hx : x ∈ Ω) (hy : y ∈ Ω) (lo : d x ≤ 0) (hi : 0 ≤ d y) :
      False := by
    obtain ⟨z,hz,e⟩ := conn.isPreconnected.intermediate_value hx hy cd ⟨lo,hi⟩
    exact angle z hz (a hz) (sub_eq_zero.mp e)
  obtain ⟨z,hz⟩ := conn.nonempty
  have cyc : adj X (adj X (adj X (adj X z))) = z := by
    unfold adj
    linear_combination (z-X)*(I^2-1)*Complex.I_sq
  have e : d z + d (adj X z) + d (adj X (adj X z)) + d (adj X (adj X (adj X z))) = 0 := by
    unfold d
    rw [cyc]
    ring
  rcases le_total (d z) 0 with l|l
  · have j (y) (hy : y ∈ Ω) : d y < 0 := lt_of_not_ge (no z y hz hy l)
    linarith [j _ (a hz),j _ (a (a hz)),j _ (a (a (a hz)))]
  have j (x) (hx : x ∈ Ω) : 0 < d x := lt_of_not_ge (fun e' => no x z hx hz e' l)
  linarith [j _ (a hz),j _ (a (a hz)),j _ (a (a (a hz)))]

end SquarePeg.TwoPoles
end
