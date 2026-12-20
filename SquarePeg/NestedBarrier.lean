import SquarePeg.HalfPlaneCrossing
import SquarePeg.TransportSeparator

/-! An outer continuum separates a bracketed wall point from every far point in the same half-plane. -/
noncomputable section
namespace SquarePeg.Nested
open Set
open scoped unitInterval

open HalfPlaneCrossing
variable {K : Set ℂ} {p q : ℂ}

def Wall (K : Set ℂ) (p : ℂ) :=
  p.re = 0 ∧ (∃ a ∈ K, a.re = 0 ∧ p.im < a.im) ∧
  (∃ b ∈ K, b.re = 0 ∧ b.im < p.im)

def fold (z : ℂ) : ℂ := z + (↑(max 0 (-z.re)) : ℂ)

theorem fold_cont : Continuous fold :=
  continuous_id.add (Complex.continuous_ofReal.comp
    (continuous_const.max Complex.continuous_re.neg))

theorem fold_right (z) : 0 ≤ (fold z).re := by
  simp only [fold,Complex.add_re,Complex.ofReal_re]
  linarith [le_max_right (0:ℝ) (-z.re)]

theorem fold_fixed {z} (r : 0 ≤ Complex.re z) : fold z = z := by
  simp [fold,max_eq_left (neg_nonpos.mpr r)]

theorem blocked (c : IsConnected K) (k : IsClosed K) (r : ∀ x ∈ K, 0 ≤ x.re)
    (m : Wall K p) (w : p ∉ K) (t : 0 ≤ q.re) (far : ∀ x ∈ K, x.re < q.re) :
    q ∉ connectedComponentIn (fold ⁻¹' K)ᶜ p := by
  intro e
  have s : p ∈ (fold ⁻¹' K)ᶜ := by simpa [fold_fixed m.1.ge] using w
  have l := (k.preimage fold_cont).isOpen_compl.connectedComponentIn (x := p)
  have d := (l.isConnected_iff_isPathConnected.mp
    ⟨⟨q,e⟩,isPreconnected_connectedComponentIn⟩).joinedIn
    p (mem_connectedComponentIn s) q e
  let g := d.somePath
  have cg := fold_cont.comp g.continuous
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp c
  obtain ⟨u,hu,h,r₁⟩ := m.2.1
  obtain ⟨v,hv,i,r₂⟩ := m.2.2
  let f := fun z : K × I => z.1.val - fold (g z.2)
  have cf : Continuous f :=
    (continuous_subtype_val.comp continuous_fst).sub (cg.comp continuous_snd)
  obtain ⟨x,y,e⟩ := moving_zero cf
    (fun x => by simp [f,fold_fixed m.1.ge,m.1,r _ x.property])
    (fun x => by simpa [f,fold_fixed t] using (far _ x.property).le)
    (a := ⟨u,hu⟩) (b := ⟨v,hv⟩)
    (fun s => by simpa [f,h] using fold_right (g s))
    (by simpa [f,fold_fixed m.1.ge] using r₁)
    (fun s => by simpa [f,i] using fold_right (g s))
    (by simpa [f,fold_fixed m.1.ge] using r₂)
  have z : x.val = fold (g y) := sub_eq_zero.mp e
  exact connectedComponentIn_subset _ _ (d.somePath_mem y)
    (show fold (g y) ∈ K by rw [← z]; exact x.property)

end SquarePeg.Nested
