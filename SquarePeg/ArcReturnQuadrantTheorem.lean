import SquarePeg.ArcReturnQuadrantCrossing
import SquarePeg.ArcReturnBoundaryArcs

/-! Prove the boundary-order step from injectivity. Only the winding inputs
remain external in the final three-quadrant theorem. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

theorem quadrant_order (c : Continuous γ) (inj : Function.Injective γ) :
    CornerOrder γ ρ := by
  intro X x Z z xz gx gz
  obtain ⟨f,cf,zero,alt⟩ := two_arcs c inj x z xz
  refine ⟨f,cf,zero,?_⟩
  intro V v vx y q
  have vz : V ≠ Z := fun e => quadrant_finish (by rwa [e]) x q
  have yz : third X V ≠ Z := fun e => quadrant_third (by rwa [e]) x q
  have yx : third X V ≠ X := (SidePasting.E_ne vx.symm (E := third X V) rfl).1
  rcases alt V v vx vz _ y yx yz with h|h
  · exact h
  obtain ⟨A,B,ca,na,cb,nb,xa,za,vb,yb,sa,sb,dis⟩ := h
  obtain ⟨e,en,cone,_⟩ := gx
  obtain ⟨w,wn,cone',_⟩ := gz
  have s := depth_strict wn xz (cone' _ x)
  have t := depth_strict en xz.symm (cone _ z)
  have j : e*(third X V-X) = Complex.I*(e*(V-X)) := by unfold third; ring
  have lo := (cone _ y).1
  rw [j,Complex.I_mul_re] at lo
  have a : (e*(V-X)).im = 0 := le_antisymm (neg_nonneg.mp lo) (cone _ v).2
  have b : (e*(third X V-X)).re = 0 := by rw [j,Complex.I_mul_re,a,neg_zero]
  have both (P : ℂ) (hp : P ∈ B) : 0 < depth e X P ∧ 0 < depth w Z P :=
    ⟨depth_strict en (fun eq => dis P hp (eq.symm ▸ xa)) (cone P (sb hp)),
     depth_strict wn (fun eq => dis P hp (eq.symm ▸ za)) (cone' P (sb hp))⟩
  obtain ⟨P,pa,pb⟩ := quadrant_crossing ca na cb nb xa za vb yb en s t both
    (fun P h => cone P (sa h)) a (cone _ v).1 b (cone _ y).2
  exact (dis P pb pa).elim

/-- A square on a curve with three distinct supporting quadrant vertices.
For signed distance, the inclusion of the positive set in the open
quadrants follows on paper from the Jordan interior lying inside its hull. -/
theorem square_three_supports (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {X Y Z : ℂ} (x : X ∈ range γ) (y : Y ∈ range γ) (z : Z ∈ range γ)
    (xy : X ≠ Y) (xz : X ≠ Z) (yz : Y ≠ Z)
    (a : Quadrant γ ρ X) (b : Quadrant γ ρ Y) (d : Quadrant γ ρ Z) :
    Exchange.HasCenteredSquare (range γ) := by
  obtain ⟨i,rfl⟩ := x
  obtain ⟨j,rfl⟩ := y
  obtain ⟨k,rfl⟩ := z
  exact square_of_three_quadrants c inj cr pos bd wrap (quadrant_order c inj)
    (fun h => xy (congrArg γ h)) (fun h => xz (congrArg γ h)) (fun h => yz (congrArg γ h))
    a b d

end SquarePeg.ArcReturn
