import SquarePeg.PairedDepthsDiagonal

/-!
# Exact choice of the third contact on the negative family

The switch can be any continuous function of the entire placement.
A fixed point of a projected request enforces the exact sign rule,
including the freedom in the tied case.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

def ContactRule (e A B : ℝ) : Prop := (0 < e → A = 0) ∧ (e < 0 → B = 0)

private theorem projected_rule {θ : I} {e : ℝ}
    (hit : θ = projIcc 0 1 zero_le_one ((θ : ℝ) - e)) :
    (0 < e → (θ : ℝ) = 0) ∧ (e < 0 → (θ : ℝ) = 1) := by
  have a := congrArg Subtype.val hit
  rw [coe_projIcc] at a
  constructor
  · intro ep
    by_contra n
    have i := θ.property.1.lt_of_ne (Ne.symm n)
    have h := max_lt i (lt_of_le_of_lt (min_le_right 1 ((θ : ℝ)-e))
      (sub_lt_self _ ep))
    exact h.ne a.symm
  intro en
  by_contra n
  have i := θ.property.2.lt_of_ne n
  have h := lt_of_lt_of_le (lt_min i (show (θ : ℝ) < θ-e by linarith))
    (le_max_right 0 _)
  exact h.ne a

variable {f g : ℝ → ℝ} {L s t h : ℝ} {θ : I}

theorem rule_of_direction {e m : ℝ} (v : Genuine f g L s t h)
    (bound : h ≤ f (s-h)+g (t-h))
    (floor : m ≤ h-(f s+g t)-(leftChange f s t h+rightChange g s t h))
    (dir : direction f g s t h θ)
    (test : θ = projIcc 0 1 zero_le_one
      (leftChange f s t h / min (leftChange f s t h+rightChange g s t h) (-m/2) - e)) :
    ContactRule e (leftChange f s t h) (rightChange g s t h) := by
  have sm : leftChange f s t h+rightChange g s t h ≤ -m/2 := by
    unfold leftChange rightChange at floor ⊢
    linarith only [floor,bound]
  have ne := (strict_sum v bound).ne
  unfold direction at dir
  have rt := (div_eq_iff ne).mpr dir
  rw [min_eq_left sm,rt] at test
  obtain ⟨a,b⟩ := projected_rule test
  constructor
  · intro ep
    rw [a ep,zero_mul] at dir
    exact dir
  intro en
  rw [b en,one_mul] at dir
  linarith only [dir]

variable {X : Type*} [MetricSpace X] {S T : X → ℝ} {K : Set (X × I)}

theorem ContactFamily.by_rule (d : ContactFamily f g L S T K)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T)
    {E : X × I → ℝ} (ce : Continuous E) :
    ∃ D ⊆ K, IsCompact D ∧ IsConnected D ∧
      (∀ p ∈ D, let h := gapAt f g L S T p
                h ≤ f (S p.1-h)+g (T p.1-h) ∧
                ContactRule (E p) (leftChange f (S p.1) (T p.1) h)
                  (rightChange g (S p.1) (T p.1) h)) ∧
      (∃ p ∈ D, f (S p.1)+g (T p.1) = gapAt f g L S T p) ∧
      ∃ p ∈ D, let h := gapAt f g L S T p
               f (S p.1-h)+g (T p.1-h) = h := by
  let H := gapAt f g L S T
  let A := fun p : X × I => leftChange f (S p.1) (T p.1) (H p)
  let B := fun p : X × I => rightChange g (S p.1) (T p.1) (H p)
  let M := fun p : X × I => H p - (f (S p.1)+g (T p.1)) - (A p+B p)
  have ch : Continuous H := gap_cont cf cg cs ct L
  have ca : Continuous A := by unfold A leftChange; fun_prop
  have cb : Continuous B := by unfold B rightChange; fun_prop
  have cm : Continuous M := by unfold M; fun_prop
  obtain ⟨z,hz,small⟩ := d.compact.exists_isMinOn d.connected.nonempty cm.continuousOn
  have mp : 0 < M z := (d.genuine z hz).gap
  let u := fun p => projIcc 0 1 zero_le_one
    (A p / min (A p+B p) (-M z/2) - E p)
  have cu : Continuous u := continuous_projIcc.comp
    ((ca.div ((ca.add cb).min continuous_const) (fun p =>
      (lt_of_le_of_lt (min_le_right (A p+B p) (-M z/2))
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr mp) (by norm_num : (0:ℝ) < 2))).ne)).sub ce)
  obtain ⟨D,sd,kd,nd,all,⟨p,hp,ep⟩,⟨q,hq,eq⟩⟩ := d.negative_sweep cf cg cs ct cu
  refine ⟨D,sd,kd,nd,?_,⟨p,hp,(outer_share (d.genuine _ (sd hp)) ep).1⟩,
    ⟨q,hq,(inner_share (d.genuine _ (sd hq)) eq).1⟩⟩
  intro y hy
  obtain ⟨dir,b⟩ := all y hy
  exact ⟨b,rule_of_direction (d.genuine _ (sd hy)) b (small (sd hy)) dir rfl⟩

end SquarePeg.ArcReturn.PairedDepths
end
