import SquarePeg.TransportPairs

/-! Square exclusion gives a strict real order and physical separation on one paired family. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z : ℝ}

open Exchange

variable {K L : Set Plane} {l r : ℝ} {S : Set Pairs}

def Ordered (γ : ℝ → ℂ) (S : Set Pairs) :=
  ((∀ x ∈ S, base Test.F x.1 < base Test.E x.2) ∨
   (∀ x ∈ S, base Test.E x.2 < base Test.F x.1)) ∧
  ∃ ε > 0, ∀ x ∈ S, ε ≤ dist (γ (base Test.F x.1)) (γ (base Test.E x.2))

theorem Matched.separated (e : Matched a K L l r S)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (f : K ⊆ live Test.F γ) (g : L ⊆ live Test.E γ) : Ordered γ S := by
  have eq (x) (hx : x ∈ S) := distinct h miss
    (f (e.2.2.1 hx).1) (g (e.2.2.1 hx).2) (e.2.2.2.1 x hx)
  have p : Continuous (fun x : Pairs => base Test.F x.1) :=
    (base_cont _).comp continuous_fst
  have q : Continuous (fun x : Pairs => base Test.E x.2) :=
    (base_cont _).comp continuous_snd
  constructor
  · have k := fixed_sign e.2.1 (p.sub q).continuousOn
      (fun x hx => sub_ne_zero.mpr (eq x hx).2)
    simpa only [Pi.sub_apply,sub_neg,sub_pos] using k
  obtain ⟨x,m,u⟩ := e.1.exists_isMinOn e.2.1.nonempty
    ((h.cont.comp p).dist (h.cont.comp q)).continuousOn
  exact ⟨_,dist_pos.mpr (eq _ m).1,fun _ i => u i⟩

theorem Matched.common (e : Matched a K L l r S) (h : Calibrated a)
    (f : K ⊆ live Test.F γ) (g : L ⊆ live Test.E γ)
    (m : z ∈ Icc l r) :
    ∃ x ∈ S, reading Test.F a x.1 = z ∧ reading Test.E a x.2 = z ∧
      prediction Test.F γ x.1 = γ z ∧ prediction Test.E γ x.2 = γ z := by
  rw [← e.2.2.2.2] at m
  obtain ⟨x,b,rfl⟩ := m
  have k := e.2.2.2.1 x b
  have i := e.2.2.1 b
  exact ⟨x,b,rfl,k.symm,(read _ h (f i.1)).2.1,
    (read _ h (g i.2)).2.1.trans (congrArg γ k.symm)⟩

end SquarePeg.Transport
