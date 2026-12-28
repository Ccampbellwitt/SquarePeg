import SquarePeg.PairedDepthsDualArc
import SquarePeg.PairedDepthsTransverseStrip

/-!
# Fill the strip between one outer pair and the moving inner equation

The first parameter runs from the reference marks to the actual
inner equation. No ordering of those two outer positions is assumed.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set
open scoped unitInterval

variable {f g : ℝ → ℝ} {s t h H T : ℝ}

def move (f g : ℝ → ℝ) (s t : ℝ) (x : I × Icc h H) : DepthTriple :=
  let y := x.2.val
  let u := (x.1 : ℝ) * retreatGap f g s t y
  (s-u,t-u,y-u)

theorem move_cont (cf : Continuous f) (cg : Continuous g) (s t h H : ℝ) :
    Continuous (move (h := h) (H := H) f g s t) := by unfold move retreatGap; fun_prop

theorem move_inner (f g : ℝ → ℝ) (s t : ℝ) (x : I × Icc h H) :
    let p := move f g s t x
    retreatGap f g p.1 p.2.1 p.2.2 = (1-(x.1 : ℝ))*retreatGap f g s t x.2.val := by
  simp only [move,retreatGap,sub_sub_sub_cancel_right]
  ring

theorem move_start (f g : ℝ → ℝ) (s t : ℝ) (y : Icc h H) :
    move f g s t (0,y) = (s,t,y.val) := by simp [move]

theorem move_fixed {y : Icc h H} (fixed : f (s-y)+g (t-y) = y) (u : I) :
    move f g s t (u,y) = (s,t,y.val) := by
  have z : retreatGap f g s t y = 0 := by unfold retreatGap; linarith
  simp [move,z]

theorem move_end (f g : ℝ → ℝ) (s t : ℝ) (y : Icc h H) :
    move f g s t (1,y) = placement f g s t y.val := by
  simp only [move,show ((1:I) : ℝ) = 1 by rfl,one_mul,placement,retreatGap,earlierHeight,
    Prod.mk.injEq]
  exact ⟨by ring,by ring,by ring⟩

theorem move_marks (hf : InCone f) (hg : InCone g)
    (size : max s t ≤ 2*T) (lo : 0 < h) (hi : H < min s t) (x : I × Icc h H) :
    let p := move f g s t x
    0 < p.2.2 ∧ p.2.2 < min p.1 p.2.1 ∧ cutoff p < 6*T ∧
      p.2.1-p.1 = t-s ∧ p.1-p.2.2 = s-x.2.val ∧ p.2.1-p.2.2 = t-x.2.val := by
  let y := x.2.val
  let u := (x.1 : ℝ)*retreatGap f g s t y
  have yp : 0 < y := lo.trans_le x.2.property.1
  have bd : y < min s t := x.2.property.2.trans_lt hi
  obtain ⟨ys,yt⟩ := lt_min_iff.mp bd
  have k := placement_marks hf hg yp.le bd
  have p : 0 < earlierHeight f g s t y := k.1
  have id : retreatGap f g s t y = y-earlierHeight f g s t y := by
    unfold retreatGap earlierHeight
    ring
  have range : 0 ≤ u ∧ u ≤ retreatGap f g s t y ∨ retreatGap f g s t y ≤ u ∧ u ≤ 0 := by
    rcases le_total 0 (retreatGap f g s t y) with n|n
    · exact .inl ⟨mul_nonneg x.1.property.1 n,mul_le_of_le_one_left n x.1.property.2⟩
    exact .inr ⟨by simpa only [one_mul] using
      mul_le_mul_of_nonpos_right x.1.property.2 n,mul_nonpos_of_nonneg_of_nonpos x.1.property.1 n⟩
  have uy : u < y := by rcases range with r|r <;> linarith only [r.2,p,yp,id]
  change 0 < y-u ∧ y-u < min (s-u) (t-u) ∧ max (s-u) (t-u) < 6*T ∧
    t-u-(s-u) = t-s ∧ s-u-(y-u) = s-y ∧ t-u-(y-u) = t-y
  refine ⟨sub_pos.mpr uy,lt_min (sub_lt_sub_right ys _) (sub_lt_sub_right yt _),?_,
    by ring,by ring,by ring⟩
  have small : max (s-y+earlierHeight f g s t y) (t-y+earlierHeight f g s t y) < 6*T :=
    k.2.2.1.trans_le (by linarith only [size])
  obtain ⟨a,b⟩ := max_lt_iff.mp small
  obtain ⟨c,d⟩ := max_le_iff.mp size
  rcases range with r|r <;> apply max_lt <;> linarith only [r.1,id,a,b,c,d,ys,yp]

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
