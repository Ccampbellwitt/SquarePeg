import SquarePeg.RunZero

/-! A local family already has all three vanishing actual indices.
No global connection between the two parent projections is needed. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test Run

variable {γ : ℝ → ℂ} {a : Sectors γ} {b : ℝ} {K : Set Plane}

theorem small_indices (h : Calibrated a) (c : IsConnected K) (s : K ⊆ hits a)
    (label : ∀ z ∈ K, Test.G.inside a z = 0 ∧ 3/4 < Test.G.span a z)
    (small : ∀ R : ℝ, 0 < R → ∃ z ∈ K, dist (pred γ z) (γ z.2) < R) :
    ∀ z ∈ K, Test.GV.inside a z = 0 ∧
      a.k.χ (pred γ z) (γ z.2) - a.k.χ (pred γ z) (γ z.1) = 1/4 := by
  apply both_zero h c s (fun z m => ⟨(label z m).1,by linarith [(label z m).2]⟩)
  intro ε e
  obtain ⟨R,hr,f⟩ := a.collar h.compact h.alpha_cont (lt_min e (show (0:ℝ) < 1/2 by norm_num))
  obtain ⟨z,m,d⟩ := small R hr
  have t := target h (s m).1
  obtain ⟨j,w⟩ := f t (s m).2.le ((dist_comm _ _).trans_lt d)
  change |Test.G.level a z - j| < min ε (1/2) at w
  have eq : Test.G.level a z - Test.G.inside a z = Test.G.span a z := a.diff t (s m).2
  rw [(label z m).1, sub_zero] at eq
  rw [eq] at w
  have lo : 0 < (j : ℝ) := by
    linarith [(label z m).2,(abs_lt.mp w).2,min_le_right ε (1/2)]
  have one : (1:ℝ) ≤ j := by
    have j₀ : 0 < j := by exact_mod_cast lo
    exact_mod_cast (show (1:ℤ) ≤ j by omega)
  exact ⟨z,m,by linarith [(abs_lt.mp w).1,min_le_left ε (1/2)]⟩

theorem Family.indices (f : Family a b) (s : Short a b) (h : Calibrated a) :
    ∃ K, Exhausted K ∧
      (∀ z ∈ K, z ∈ band b ∧ r a z = 0 ∧ 3/4 < Test.G.span a z ∧
        Test.G.inside a z = 0 ∧ Test.GV.inside a z = 0 ∧
        a.k.χ (pred γ z) (γ z.2) - a.k.χ (pred γ z) (γ z.1) = 1/4) ∧
      ((∀ z ∈ K, a.ρ (atPair γ Test.G.W z) < 0) ∨
       (∀ z ∈ K, 0 < a.ρ (atPair γ Test.G.W z))) ∧
      ∃ g, (∀ z ∈ K, g z < z.1 ∧ pred γ z = γ (g z)) ∧
        ∃ e > 0, ∀ d : ℝ, 0 < d → d < e → ∃ z ∈ K, Retreat γ g (Real.sqrt 2)⁻¹ d z := by
  obtain ⟨g,L,m,c,l,hit,sign,d,hd,hits⟩ := f
  have sub : (⋃ n, L n) ⊆ Diagonal.hits a := by
    intro z hz
    obtain ⟨u,_,p,_⟩ := hit _ hz
    exact ⟨s.strip u,(a.boundary _).mpr ⟨_,p.symm⟩⟩
  have small (R : ℝ) (hr : 0 < R) :
      ∃ z ∈ ⋃ n, L n, dist (pred γ z) (γ z.2) < R := by
    obtain ⟨u,hu,e⟩ := exists_between (lt_min hd hr)
    obtain ⟨z,w,e₀,_⟩ := hits u hu (lt_min_iff.mp e).1
    refine ⟨z,w,?_⟩
    rw [(hit z w).2.2.1]
    exact (dist_le_radius h.cont _ ⟨min_le_left ..,le_max_left ..⟩).trans_lt
      (e₀.trans_lt (lt_min_iff.mp e).2)
  have r := small_indices h l sub (fun z u => (hit z u).2.2.2) small
  refine ⟨_,⟨l,L,m,c,rfl⟩,?_,sign,g,?_,d,hd,hits⟩
  · intro z u
    obtain ⟨o,_,_,e,s⟩ := hit z u
    exact ⟨o,(sub u).2,s,e,r z u⟩
  intro z u
  exact ⟨(hit z u).2.1,(hit z u).2.2.1⟩

end SquarePeg.SidePasting.Diagonal
