import SquarePeg.PairedDepthsSignedGrid

/-!
# Reading a masked grid count on a scalar root set

Only coincidence of the field with the reference path at the roots
is needed. The scalar function may have multiple roots in each fiber.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Real Grid Filter AlignedIncidence
open scoped unitInterval

variable {V : Face → ℂ} {N : Face → ℝ} {v : I → ℂ}

structure RootData (V : Face → ℂ) (N : Face → ℝ) (v : I → ℂ) : Prop where
  field : Continuous V
  scalar : Continuous N
  path : Continuous v
  nz : ∀ u, v u ≠ 0
  left : (v 0).im ≠ 0
  right : (v 1).im ≠ 0
  neg : ∀ u, N (u,0) < 0
  pos : ∀ u, 0 < N (u,1)
  agree : ∀ p, N p = 0 → V p = v p.1

theorem RootData.inside (D : RootData V N v) {p : Face} {M : Face → ℝ}
    (neg : M (p.1,0) < 0) (pos : 0 < M (p.1,1))
    (eq : M p = 0) (zero : (v p.1).im = 0) : Interior p := by
  refine ⟨fun e => D.left (e ▸ zero),fun e => D.right (e ▸ zero),?_,?_⟩
  · intro e
    rw [← e,Prod.mk.eta,eq] at neg
    exact (lt_irrefl _ neg)
  intro e
  rw [← e,Prod.mk.eta,eq] at pos
  exact lt_irrefl _ pos

theorem RootData.freeze (D : RootData V N v) :
    ∀ᶠ n : ℕ in atTop, signedGrid V N n =
      signedGrid (fun p => v p.1) N n := by
  let W := fun p : Cube => V p.2 + (p.1.val:ℂ) * (v p.2.1 - V p.2)
  have cw : Continuous W := by
    have f := D.field
    have h := D.path
    unfold W
    fun_prop
  have e (p : Cube) (np : N p.2 = 0) : W p = v p.2.1 := by
    simp [W,D.agree _ np]
  have i (p : Cube) (np : N p.2 = 0) (h : (W p).im = 0) : Interior p.2 := by
    rw [e _ np] at h
    exact D.inside (p := p.2) (M := N) (D.neg _) (D.pos _) np h
  have nz (p : Cube) (np : N p.2 = 0) : W p ≠ 0 := by
    rw [e _ np]
    exact D.nz _
  have z : (fun p => W (0,p)) = V := by funext p; simp [W]
  have o : (fun p => W (1,p)) = fun p => v p.1 := by funext p; simp [W]
  filter_upwards [grid_invariant cw (D.scalar.comp continuous_snd) i nz] with n h
  simpa only [z,o,Function.comp_apply] using h

def blend (a b : ℝ) (t : I) := (1-t.val)*a+t.val*b

theorem blend_neg {a b : ℝ} (ap : a < 0) (bp : b < 0) (t : I) : blend a b t < 0 := by
  unfold blend
  rcases t.property.1.eq_or_lt with z|p
  · rw [← z]
    simpa using ap
  exact add_neg_of_nonpos_of_neg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) ap.le)
    (mul_neg_of_pos_of_neg p bp)

theorem blend_pos {a b : ℝ} (ap : 0 < a) (bp : 0 < b) (t : I) : 0 < blend a b t := by
  have e := blend_neg (neg_lt_zero.mpr ap) (neg_lt_zero.mpr bp) t
  unfold blend at *
  linarith only [e]

theorem RootData.flatten (D : RootData V N v) :
    ∀ᶠ n : ℕ in atTop, signedGrid V N n =
      signedGrid (fun p => v p.1) (fun p => rowHeight p.2) n := by
  let W := fun p : Cube => v p.2.1
  let M := fun p : Cube => blend (N p.2) (rowHeight p.2.2) p.1
  have cw : Continuous W := D.path.comp (continuous_fst.comp continuous_snd)
  have cm : Continuous M := by
    have f := D.scalar
    unfold M blend rowHeight
    fun_prop
  have i (p : Cube) (np : M p = 0) (h : (W p).im = 0) : Interior p.2 :=
    D.inside (p := p.2) (M := fun q => M (p.1,q))
      (blend_neg (D.neg _) (by norm_num [rowHeight] : rowHeight 0 < 0) p.1)
      (blend_pos (D.pos _) (by norm_num [rowHeight] : 0 < rowHeight 1) p.1) np h
  have z : (fun p => M (0,p)) = N := by funext p; simp [M,blend]
  have o : (fun p => M (1,p)) = fun p => rowHeight p.2 := by funext p; simp [M,blend]
  filter_upwards [D.freeze,grid_invariant cw cm i (fun p _ => D.nz _)] with n h k
  rw [z,o] at k
  exact h.trans k

end SquarePeg.ArcReturn.PairedDepths
end
