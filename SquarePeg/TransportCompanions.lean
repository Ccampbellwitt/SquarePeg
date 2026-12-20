import SquarePeg.TransportSides
import SquarePeg.TransportJoint

/-! Propagation from a bottom contact to the whole protected family. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

open Exchange

theorem plus_corner (γ : ℝ → ℂ) (d b r : ℝ) (z : γ d = 0) (x : I) :
    companion Test.F γ (Path.segment (d,b) (d,r) x) = Complex.I * γ (seg b r x) := by
  have e : Path.segment (d,b) (d,r) x = (d,seg b r x) := by
    apply Prod.ext <;> simp [Path.segment_apply,AffineMap.lineMap_apply_module,seg] <;> ring
  simp [e,companion,Test.atPair,Test.W,z]

theorem minus_corner (γ : ℝ → ℂ) (d c s : ℝ) (z : γ (d+1) = 0) (x : I) :
    companion Test.E γ (Path.segment (c,d+1) (s,d+1) x) = -Complex.I * γ (seg c s x) := by
  have e : Path.segment (c,d+1) (s,d+1) x = (seg c s x,d+1) := by
    apply Prod.ext <;> simp [Path.segment_apply,AffineMap.lineMap_apply_module,seg] <;> ring
  simp [e,companion,Test.atPair,Test.W,z]

theorem extend_sign {X : Type*} {K : Set X} {f : X → ℝ} {x : X}
    (h : (∀ u ∈ K, f u < 0) ∨ (∀ u ∈ K, 0 < f u)) (m : x ∈ K) :
    (f x < 0 → ∀ u ∈ K, f u < 0) ∧ (0 < f x → ∀ u ∈ K, 0 < f u) := by
  rcases h with a|b
  · exact ⟨fun _ => a,fun t => (not_lt.mpr (a _ m).le t).elim⟩
  exact ⟨fun t => (not_lt.mpr (b _ m).le t).elim,fun _ => b⟩

def Opposite (a : Sectors γ) (K L : Set Plane) :=
  Oppose K L (fun x => a.ρ (companion Test.F γ x)) (fun y => a.ρ (companion Test.E γ y))

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s l v : ℝ} {K L : Set Plane}

theorem UnitPair.children (u : UnitPair A k b s d T) (f : NoExtra A b s)
    (p : Covers Test.F k (d,b) (d,A.r) l v K)
    (q : Covers Test.E k (A.c,d+1) (s,d+1) l v L) : Opposite k K L := by
  obtain ⟨x,mx,hx,_⟩ := p.2.1
  obtain ⟨y,my,hy,_⟩ := q.2.1
  have e := extend_sign (f := fun t => k.ρ (companion Test.F A.γ t)) p.1.side hx
  have g := extend_sign (f := fun t => k.ρ (companion Test.E A.γ t)) q.1.side hy
  dsimp only at e g
  rw [plus_corner _ _ _ _ u.origin] at e
  rw [minus_corner _ _ _ _ ((u.calibrated.periodic _).trans u.origin)] at g
  rcases u.opposite f with ⟨a,c⟩|⟨a,c⟩
  · exact .inl ⟨e.1 (a _ (seg_strict u.br mx)),g.2 (c _ (seg_strict u.cs my))⟩
  exact .inr ⟨e.2 (a _ (seg_strict u.br mx)),g.1 (c _ (seg_strict u.cs my))⟩

end SquarePeg.Transport
