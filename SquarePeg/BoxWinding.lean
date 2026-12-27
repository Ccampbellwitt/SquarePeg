import SquarePeg.DiagonalMeans
import SquarePeg.GridEdges
import SquarePeg.GridLocal
import SquarePeg.GridSeparation
import SquarePeg.MaskedFlux

/-!
# Winding on the end of a cube

Convert the angular grid sums to the changes of four continuous edge
arguments. This transfers parity and continuation to arbitrary continuous
families of the diagonal-mean equation.
-/

noncomputable section
namespace SquarePeg.BoxWinding
open Real Filter Mirror Grid DiagonalMeans
open scoped unitInterval

private theorem edge_limit {f : I → ℂ} (cf : Continuous f) (hf : ∀ t, f t ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∑ i ∈ Finset.range n, edge f n i = change f := by
  obtain ⟨l,hl⟩ := (show Clear f from ⟨cf,hf⟩).lift
  obtain ⟨ε,hε,H⟩ := edge_sum_lift hl.1 hl.2
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn hs
  exact (H n hn hs).trans hl.eval.symm

def initial (G : Cube → ℂ) : Box → ℂ := fun p => G (0,p)

def gridSum (G : Cube → ℂ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, (edge (fun t => G (0,1,t)) n k -
    edge (fun t => G (0,0,t)) n k)) -
  (∑ j ∈ Finset.range n, (edge (fun t => G (0,t,1)) n j -
    edge (fun t => G (0,t,0)) n j))

variable {G : Cube → ℂ} {h : Cube → ℝ}

theorem initial_sum (cg : Continuous G) (nz : ∀ x, G x = 0 → Inside x.2) :
    ∀ᶠ n : ℕ in atTop, gridSum G n = circulation (initial G) := by
  have hr := edge_limit (f := fun t => G (0,1,t)) (by fun_prop)
    (fun t e => (nz (0,1,t) e).2.1 rfl)
  have hl := edge_limit (f := fun t => G (0,0,t)) (by fun_prop)
    (fun t e => (nz (0,0,t) e).1 rfl)
  have ht := edge_limit (f := fun t => G (0,t,1)) (by fun_prop)
    (fun t e => (nz (0,t,1) e).2.2.2 rfl)
  have hb := edge_limit (f := fun t => G (0,t,0)) (by fun_prop)
    (fun t e => (nz (0,t,0) e).2.2.1 rfl)
  filter_upwards [hr,hl,ht,hb] with n h₁ h₂ h₃ h₄
  rw [gridSum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,h₁,h₂,h₃,h₄]
  rfl

/-- An antiperiodic sign choice on the zeros contradicts one full turn. -/
theorem alternating_zero (cg : Continuous G) (ch : Continuous h)
    (nz : ∀ x, G x = 0 → Inside x.2)
    (same : ∀ j k : I, G (1,j,k) = G (0,j,k))
    (flip : ∀ j k : I, h (1,j,k) = -h (0,j,k))
    (ht : circulation (initial G) = -(2 * π)) :
    ∃ x, G x = 0 ∧ h x = 0 := by
  by_contra bad
  have sep (x : Cube) (e : G x = 0) : h x ≠ 0 := fun H => bad ⟨x,e,H⟩
  have even : ∀ᶠ n : ℕ in atTop, ∃ m : ℤ, gridSum G n = 2 * π * (2 * (m:ℝ)) :=
    even_cube_flux cg ch nz sep same flip
  obtain ⟨n,hs,m,hm⟩ := ((initial_sum cg nz).and even).exists
  have e : (2:ℝ) * m = -1 := by
    apply mul_left_cancel₀ (by positivity : (2:ℝ)*π ≠ 0)
    rw [← hm,hs,ht,mul_neg_one]
  have : 2 * m = -1 := by exact_mod_cast e
  omega

theorem spans (cg : Continuous G) (nz : ∀ x, G x = 0 → Inside x.2)
    (hn : circulation (initial G) ≠ 0) : Spans G 0 1 := by
  by_contra h
  obtain ⟨f,cf,sep⟩ := grid_separation cg h
  obtain ⟨δ,hδ,loc⟩ := uniform_local cg cf nz sep
  obtain ⟨n,eq,pos,small⟩ := ((initial_sum cg nz).and
    ((eventually_gt_atTop (0:ℕ)).and
      (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)))).exists
  exact hn (eq.symm.trans (cube_flux G f loc n pos small))

/-- Any continuous motion of both prescribed diagonal means inside
the allowed band admits a connected set of solutions meeting both ends. -/
theorem moving_means {γ : ℝ → ℂ} (D : ChartBundle.ChartData γ)
    {s β : I → ℝ} (cs : Continuous s) (cb : Continuous β)
    (hb : ∀ t, β t ∈ Set.Ioo (0:ℝ) 1) :
    Spans (fun x => mismatch γ (s x.1) (β x.1) x.2) 0 1 := by
  refine spans ?_ (fun x hx => zero_inside D (hb x.1) hx) ?_
  · have cg := D.cont
    unfold mismatch a b c d
    fun_prop
  · change circulation (mismatch γ (s 0) (β 0)) ≠ 0
    rw [boundary_turn D _ (hb 0)]
    exact neg_ne_zero.mpr (by positivity)

end SquarePeg.BoxWinding
end
