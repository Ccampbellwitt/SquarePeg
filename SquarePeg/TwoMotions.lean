import SquarePeg.JoinedFlux

/-! A connected set of actual zeros reaches both exits.
The two motions must share the full initial test. -/

noncomputable section
namespace SquarePeg.FluxBridge
open Set Grid DiagonalMeans
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

def Active (F : X → ℂ) (g : X → ℝ) := {x | F x = 0 ∧ 0 ≤ g x}

def Bridges (K A B : Set X) : Prop :=
  ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ (∃ x ∈ S, x ∈ A) ∧ (∃ y ∈ S, y ∈ B)

/-- All exits with zero level, and those on the outer faces of the cube,
must be included. No control on a negative-level zero is needed. -/
def Exit (F : X → ℂ) (g : X → ℝ) (L : Cube → X) (A : Set X) : Prop :=
  ∀ p, L p ∈ Active F g → (g (L p) = 0 ∨ Outer p) → L p ∈ A

omit [MetricSpace X] in
private theorem pos_mask {G : X → ℂ} {g f : X → ℝ} {L : Cube → X} {A : Set X}
    (ex : Exit G g L A) (one : ∀ x ∈ Active G g, x ∈ A → f x = 1)
    (bin : ∀ x ∈ Active G g, f x = 0 ∨ f x = 1) :
    (∀ p, G (L p) = 0 → max (f (L p) - 1/2) (-g (L p)) ≠ 0) ∧
    (∀ p, G (L p) = 0 → Outer p → 0 < max (f (L p) - 1/2) (-g (L p))) := by
  have positive (p) (e : G (L p) = 0) (m : g (L p) = 0 ∨ Outer p) :
      0 < max (f (L p) - 1/2) (-g (L p)) := by
    rcases lt_or_ge (g (L p)) 0 with h|h
    · exact lt_max_of_lt_right (neg_pos.mpr h)
    have a : L p ∈ Active G g := ⟨e,h⟩
    rw [one _ a (ex p a m)]
    exact lt_max_of_lt_left (by norm_num)
  refine ⟨?_,fun p e h => positive p e (.inr h)⟩
  intro p e
  rcases lt_trichotomy (g (L p)) 0 with h|h|h
  · exact (lt_max_of_lt_right (neg_pos.mpr h)).ne'
  · exact (positive p e (.inl h)).ne'
  rcases bin (L p) ⟨e,h.le⟩ with t|t
  · rw [t]
    exact (max_lt (by norm_num) (neg_neg_of_pos h)).ne
  · rw [t]
    exact (lt_max_of_lt_left (by norm_num)).ne'

theorem join_motions (F : X → ℂ) (g : X → ℝ) (L R : Cube → X)
    (cf : Continuous F) (cg : Continuous g) (cl : Continuous L) (cr : Continuous R)
    (compact : IsCompact (Active F g))
    (same : ∀ p, L (0,p) = R (0,p))
    (ini : ∀ p, F (L (0,p)) = 0 → Inside p ∧ 0 < g (L (0,p)))
    (jump : circulation (fun p => F (L (0,p))) ≠ 0)
    (A B : Set X) (ca : IsClosed A) (cb : IsClosed B)
    (ea : Exit F g L A) (eb : Exit F g R B) :
    Bridges (Active F g) A B := by
  by_contra bad
  obtain ⟨f,fc,one,zero,bin,_⟩ := RayEscape.mask compact ca cb bad
  let a := fun p => max (f (L p) - 1/2) (-g (L p))
  let b := fun p => max ((1 - f (R p)) - 1/2) (-g (R p))
  obtain ⟨sa,oa⟩ := pos_mask ea one bin
  obtain ⟨sb,ob⟩ := pos_mask (f := fun x => 1 - f x) eb
    (fun x _ h => by simp [zero x h])
    (fun x h => by rcases bin x h with t|t <;> simp [t])
  apply jump
  refine no_partition (F ∘ L) (F ∘ R) a b (cf.comp cl) (cf.comp cr)
    (by unfold a; fun_prop) (by unfold b; fun_prop)
    (fun p => congrArg F (same p)) (fun p e => (ini p e).1) ?_ sa sb oa ob
  intro p e
  have hp := (ini p e).2
  unfold a b
  rw [← same]
  rcases bin (L (0,p)) ⟨e,hp.le⟩ with h|h <;> rw [h]
  · exact mul_neg_of_neg_of_pos (max_lt (by norm_num) (neg_neg_of_pos hp))
      (lt_max_of_lt_left (by norm_num))
  · exact mul_neg_of_pos_of_neg (lt_max_of_lt_left (by norm_num))
      (max_lt (by norm_num) (neg_neg_of_pos hp))

end SquarePeg.FluxBridge
