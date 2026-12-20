import SquarePeg.TransportWings

/-! At an isolated shared vertex the two whole open wings have opposite strict signs. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {W : I → ℂ} {d z : ℝ}

def Oppose {X Y : Type*} (K : Set X) (L : Set Y) (f : X → ℝ) (g : Y → ℝ) :=
  ((∀ x ∈ K, f x < 0) ∧ (∀ y ∈ L, 0 < g y)) ∨
  ((∀ x ∈ K, 0 < f x) ∧ (∀ y ∈ L, g y < 0))

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

theorem UnitPair.opposite (u : UnitPair A k b s d T) (f : NoExtra A b s) :
    Oppose (Ioo b A.r) (Ioo A.c s) (fun t => k.ρ (Complex.I * A.γ t))
      (fun t => k.ρ (-Complex.I * A.γ t)) := by
  have q := u.reverse f.1
  have e := q.start
  have v := q.finish
  have p := q.back
  simp only [Function.comp_apply,unitInterval.symm_zero,unitInterval.symm_one,
    begin_seg,end_seg] at e v p
  have l (t) := wing_end (a := k) (w := Complex.I) (e.symm ▸ mem_range_self _)
    (v.symm ▸ mem_range_self _) (seg_mem u.br t)
  have r (t) := wing_end (a := k) (w := -Complex.I) (p.2.symm ▸ mem_range_self _)
    (p.1.symm ▸ mem_range_self _) (seg_mem u.cs (σ t))
  have h := u.calibrated
  rcases constant_wing h u.br f.1 with x|x <;> rcases constant_wing h u.cs f.2 with y|y
  · exact (q.no_outside h (fun t => (l t).elim le_of_eq (fun w => (x _ w).le))
      (fun t => (r t).elim le_of_eq (fun w => (y _ w).le))).elim
  · exact .inl ⟨x,y⟩
  · exact .inr ⟨x,y⟩
  exact (q.no_inside h (fun t => (l t).elim ge_of_eq (fun w => (x _ w).le))
    (fun t => (r t).elim ge_of_eq (fun w => (y _ w).le))).elim

end SquarePeg.Transport
