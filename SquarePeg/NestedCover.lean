import SquarePeg.NestedEdge

/-! Keep the selected component on the half inherited from the parents. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {p q : Plane} {j : Test} {S : Set Plane} {l u : ℝ}

theorem cover (t : Transport.Joined j a p q d S) (w : Leaning j S d e) (gen : Genuine j γ S)
    (g : e = 1 ∨ e = -1) (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (m : z ∈ Icc l u) (mz : z ∈ Ioo d (d+1))
    (clear : ∀ x, ∀ y ∈ Icc l u, probe j γ p q x ≠ γ y)
    (n : score a (probe j γ p q) z ≠ score a (probe j γ p q) d) :
    ∃ K, Covers j a p q l u K ∧ Leaning j K d e ∧ OnEdge j p q d K := by
  let r := fun v => -a.ρ (prediction j γ (push j a p q d e v))
  have c : Continuous (push j a p q d e) := (bend_cont h j p q e).comp (clamp_cont j d e)
  have cr : Continuous r := (a.cr.comp ((j.continuous h.cont).2.2.1.comp c)).neg
  have eq : r ∘ Path.segment p q = Transport.residual a (probe j γ p q) := by
    funext x
    simp only [Function.comp_apply,r,push_edge t,Transport.residual,probe]
  have neg (v) (y : v ∈ S) : r v < 0 := by
    unfold r
    rw [push,Function.comp_apply,clamp_eq (w y),bend_eq a e (Or.inr (gen v y))]
    exact neg_neg_of_pos (t.pos v y)
  have ct := charged h (probe_cont j h p q) (t.nontrivial h)
    (fun x => clear x z m) t.initial t.final mz n (t.bottom h)
  rw [← eq] at ct
  obtain ⟨K,k,b,sub,f,⟨x,hx,lx⟩,⟨y,hy,uy⟩⟩ :=
    carry cr t.connected t.ordered neg t.left t.right ct
  have i : push j a p q d e '' K ⊆ live j γ := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨push_mem a j p q d e (sub hv),(a.boundary _).mp (neg_eq_zero.mp (f v hv))⟩
  refine ⟨push j a p q d e '' K,?_,?_,?_⟩
  · exact t.from_bracket h miss m clear (k.image c) (b.image _ c.continuousOn) i
      ⟨_,hx,push_edge t e x⟩ lx ⟨_,hy,push_edge t e y⟩ uy
  · rintro _ ⟨v,_,rfl⟩
    exact push_half g j a p q v d
  rintro _ ⟨v,t,rfl⟩
  exact push_wall g h miss (i ⟨v,t,rfl⟩)

end SquarePeg.Nested
