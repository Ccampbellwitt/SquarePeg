import SquarePeg.ParabolicAngularCritical

namespace SquarePeg

/-- The opposite directed chord strictly enlarges the forward arc. -/
theorem completionPropagation_gap (g0 g1 g2 g3 : ℝ)
    (hs : g0+g1+g2+g3=1) (h1 : 0<g1) (h3 : 0<g3) :
    1-g2-g0=g1+g3 ∧ g0<1-g2 := by
  constructor <;> linarith

/-- The arc increase is bounded below by twice a parameter modulus. -/
theorem completionPropagation_modulus (g0 g1 g2 g3 e : ℝ)
    (hs : g0+g1+g2+g3=1) (h1 : e≤g1) (h3 : e≤g3) :
    2*e≤(1-g2)-g0 := by linarith

/-- Iteration of a lower bound on a scalar displacement. -/
theorem completionPropagation_iterate (q : ℕ → ℝ) (d : ℝ)
    (step : ∀ n : ℕ, q n+d≤q (n+1)) (n : ℕ) :
    q 0+(n : ℝ)*d≤q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    linarith [step n]

/-- Strictly increasing perpendicular positions give a finite chain bound. -/
theorem completionPropagation_length_bound (N d D z : ℝ)
    (hstep : N*d<z) (hdiam : z≤D) : N*d<D := by linarith

/-- The available forward gap gives a stronger bound depending on the initial chord. -/
theorem completionPropagation_gap_budget (N e h0 hN : ℝ)
    (hstep : h0+N*(2*e)≤hN) (hend : hN<1) :
    N*(2*e)<1-h0 := by linarith

/-- Forward and reversed backward chains share the same displacement budget. -/
theorem completionPropagation_two_sided_budget (n m d D l r : ℝ)
    (hl : n*d≤l) (hr : m*d≤r) (hdiam : l+r≤D) :
    (n+m)*d≤D := by linarith

/-- A countermodel to propagation using cyclic parameter data alone.
The two short parameter gaps are h and h*(1-h)/4. -/
noncomputable def completionPropagation_modelC (h : ℝ) : ℝ := (1+h)/2

noncomputable def completionPropagation_modelD (h : ℝ) : ℝ :=
  completionPropagation_modelC h+h*(1-h)/4

theorem completionPropagation_model_order (h : ℝ) (h0 : 0<h) (h1 : h<1) :
    0<h ∧ h<completionPropagation_modelC h ∧
    completionPropagation_modelC h<completionPropagation_modelD h ∧
    completionPropagation_modelD h<1 := by
  have hp : 0<h*(1-h) := mul_pos h0 (by linarith)
  have hm : h*(1-h)<1-h := by
    nlinarith [mul_pos (show 0<1-h by linarith) (show 0<1-h by linarith)]
  unfold completionPropagation_modelD completionPropagation_modelC
  exact ⟨h0, by linarith, by linarith, by linarith⟩

/-- All sources in the abstract relation have increasing lifted endpoints;
all targets have decreasing endpoints. No two steps can be composed. -/
theorem completionPropagation_no_composition (x y z : ℝ × ℝ)
    (hxy : x.1<x.2 ∧ y.2<y.1)
    (hyz : y.1<y.2 ∧ z.2<z.1) : False := by
  linarith [hxy.2, hyz.1]

/-- A graceful edge and its reversed opposite both obey the countermodel ordering. -/
theorem completionPropagation_model_edges (h : ℝ) (h0 : 0<h) (h1 : h<1) :
    (0<h ∧ completionPropagation_modelC h<completionPropagation_modelD h) ∧
    (completionPropagation_modelC h<completionPropagation_modelD h ∧ 0<h) := by
  have H := completionPropagation_model_order h h0 h1
  exact ⟨⟨h0,H.2.2.1⟩,⟨H.2.2.1,h0⟩⟩

/-- Abstract relation on endpoint representatives in the cut circle. -/
def completionPropagation_modelRelation (x y : ℝ × ℝ) : Prop :=
  ∃ h : ℝ, 0<h ∧ h<1 ∧
    ((x=(0,h) ∧ y=(completionPropagation_modelD h,completionPropagation_modelC h)) ∨
     (x=(completionPropagation_modelC h,completionPropagation_modelD h) ∧ y=(h,0)))

theorem completionPropagation_model_source (h : ℝ) (h0 : 0<h) (h1 : h<1) :
    completionPropagation_modelRelation (0,h)
      (completionPropagation_modelD h,completionPropagation_modelC h) := by
  exact ⟨h,h0,h1,Or.inl ⟨rfl,rfl⟩⟩

theorem completionPropagation_model_oriented (x y : ℝ × ℝ)
    (H : completionPropagation_modelRelation x y) :
    x.1<x.2 ∧ y.2<y.1 := by
  obtain ⟨h,h0,h1,hh⟩ := H
  have hc := (completionPropagation_model_order h h0 h1).2.2.1
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨h0,hc⟩
  · exact ⟨hc,h0⟩

theorem completionPropagation_model_no_two_steps (x y z : ℝ × ℝ)
    (hxy : completionPropagation_modelRelation x y)
    (hyz : completionPropagation_modelRelation y z) : False := by
  exact completionPropagation_no_composition x y z
    (completionPropagation_model_oriented x y hxy)
    (completionPropagation_model_oriented y z hyz)

end SquarePeg
