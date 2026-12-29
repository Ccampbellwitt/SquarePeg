import SquarePeg.InsideInterval
import SquarePeg.SlantedExcursion

/-! # Transferring a jump from one arc to a complementary arc

The terminal row may cross the cut. Only its net jump must vanish.
The next interval is selected from any closed safe set on the two walls.
-/
noncomputable section
namespace SquarePeg.GapTransfer
open Set Real Support Exchange AlignedIncidence GapDeformation SideIndex
open scoped unitInterval

/-- Under nonvanishing, a jump must pass to one of the other three sides. -/
theorem transfer (F : I × I → ℂ) (cf : Continuous F) (nz : ∀ p, F p ≠ 0)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (finish : ¬ Changes (fun u => bearing (F (u,1))) 0 1) :
    ∃ e : I, (e = 0 ∨ e = 1) ∧ Changes (fun v => bearing (F (e,v))) 0 1 := by
  let z := fun p => bearing (F p)
  have cz : Continuous z := continuous_bearing cf nz
  obtain ⟨l,cl,el⟩ := rectLift z cz
  let r := fun p => l p - cut 0 (z p)
  have top : r (0,1) = r (1,1) := by
    by_contra h
    exact finish ⟨fun u => l (u,1),(cl.comp (continuous_id.prodMk
      continuous_const)).continuousOn,fun u _ => el (u,1),h⟩
  by_contra! no
  have wall (v : I) (h : v = 0 ∨ v = 1) : r (v,0) = r (v,1) := by
    by_contra he
    exact no v h ⟨fun t => l (v,t),(cl.comp (continuous_const.prodMk
      continuous_id)).continuousOn,fun t _ => el (v,t),he⟩
  have equal := (wall 0 (.inl rfl)).trans (top.trans (wall 1 (.inr rfl)).symm)
  obtain ⟨b,cb,eb,jump⟩ := start
  have bot : Continuous (fun u : I => l (u,0)) := cl.comp (continuous_id.prodMk continuous_const)
  have diff := constant_exp (v := 1) isPreconnected_Icc (cb.sub bot.continuousOn)
    (fun t ht => by rw [Circle.exp_sub, eb t ht, el]; exact div_self' _)
    (left_mem_Icc.mpr (show (0:I) ≤ 1 by exact zero_le_one))
    (right_mem_Icc.mpr (show (0:I) ≤ 1 by exact zero_le_one))
  apply jump
  change b 0 - cut 0 (z (0,0)) = b 1 - cut 0 (z (1,0))
  unfold r at equal
  linarith

theorem localize {z : I → Circle} (cz : Continuous z) (jump : Changes z 0 1)
    {T : Set I} (closed : IsClosed T) (left : (0:I) ∈ T) (right : (1:I) ∈ T)
    (avoid : ∀ t ∈ T, z t ≠ Circle.exp 0) :
    ∃ x ∈ T, ∃ y ∈ T, x < y ∧ (∀ t ∈ Ioo x y, t ∉ T) ∧ Changes z x y := by
  obtain ⟨l,cl,el,ne⟩ := jump
  have sub : T ⊆ Icc (0:I) 1 := fun _ _ => ⟨bot_le,le_top⟩
  have c := (cl.mono sub).sub (cut_cont continuousOn_const cz.continuousOn avoid)
  have eq (t) (h : t ∈ T) : Circle.exp (l t - cut 0 (z t)) = 1 := by
    rw [Circle.exp_sub,el _ (sub h),exp_cut,div_self']
  obtain ⟨x,hx,y,hy,xy,gap,diff⟩ := one_gap closed left right c eq ne
  have inc : Icc x y ⊆ Icc (0:I) 1 := fun _ _ => ⟨bot_le,le_top⟩
  exact ⟨x,hx,y,hy,xy,gap,l,cl.mono inc,fun t ht => el t (inc ht),diff⟩

/-- At least one wall carries a full passage in a single complementary
interval of the prescribed closed set. No finite partition is assumed. -/
theorem transfer_interval (F : I × I → ℂ) (cf : Continuous F) (nz : ∀ p, F p ≠ 0)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (finish : ¬ Changes (fun u => bearing (F (u,1))) 0 1)
    {T : Set I} (closed : IsClosed T) (left : (0:I) ∈ T) (right : (1:I) ∈ T)
    (safe : ∀ e : I, e = 0 ∨ e = 1 → ∀ t ∈ T, ∀ s ∈ Icc 0 (π/2),
      bearing (F (e,t)) ≠ Circle.exp s) :
    ∃ e : I, (e = 0 ∨ e = 1) ∧ ∃ x ∈ T, ∃ y ∈ T, x < y ∧
      (∀ t ∈ Ioo x y, t ∉ T) ∧ Changes (fun v => bearing (F (e,v))) x y ∧
      ∃ a b : I, x < a ∧ a < b ∧ b < y ∧
        ((bearing (F (e,a)) = Circle.exp 0 ∧ bearing (F (e,b)) = Circle.exp (π/2)) ∨
        (bearing (F (e,a)) = Circle.exp (π/2) ∧ bearing (F (e,b)) = Circle.exp 0)) ∧
        ∀ t ∈ Ioo a b, ∃ s ∈ Ioo 0 (π/2), bearing (F (e,t)) = Circle.exp s := by
  obtain ⟨e,he,j⟩ := transfer F cf nz start finish
  have c : Continuous (fun v => bearing (F (e,v))) :=
    (continuous_bearing cf nz).comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,y,hy,lt,gap,ch⟩ := localize c j closed left right
    (fun t ht => safe e he t ht 0 ⟨le_rfl,by positivity⟩)
  exact ⟨e,he,x,hx,y,hy,lt,gap,ch,Slanted.quarter_passage lt.le
    (safe e he x hx) (safe e he y hy) ch⟩

/-- Two stages. Any zero may belong to the first or second product.
The shared wall is allowed to cross the cut. -/
theorem two_stage (F H : I × I → ℂ) (cf : Continuous F) (ch : Continuous H)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (bottom : ∀ v, Safe (F (0,v))) (top : ∀ u, Safe (F (u,1)))
    (glue : ∀ v, H (v,0) = F (1,v))
    (ends : ∀ v : I, v = 0 ∨ v = 1 → ∀ w : I, Safe (H (v,w)))
    (last : ∀ v, Safe (H (v,1))) :
    (∃ p, F p = 0) ∨ ∃ p, H p = 0 := by
  apply or_iff_not_imp_left.mpr
  intro no
  push_neg at no
  have safe_row (g : I → ℂ) (cg : Continuous g) (ng : ∀ t, g t ≠ 0)
      (s : ∀ t, Safe (g t)) : ¬ Changes (fun t => bearing (g t)) 0 1 := by
    rintro ⟨l,c,e,ne⟩
    have cutc := cut_cont (S := Icc (0:I) 1) (t := fun _ => 0) continuousOn_const
      (continuous_bearing cg ng).continuousOn (fun t _ => (s t).avoid)
    exact ne (constant_exp (v := 1) isPreconnected_Icc (c.sub cutc)
      (fun t ht => by rw [Circle.exp_sub,e t ht,exp_cut,div_self'])
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one))
  obtain ⟨e,h,j⟩ := transfer F cf no start (safe_row _
    (cf.comp (continuous_id.prodMk continuous_const)) (fun u => no (u,1)) top)
  rcases h with rfl|rfl
  · exact False.elim (safe_row _ (cf.comp (continuous_const.prodMk continuous_id))
      (fun v => no (0,v)) bottom j)
  · obtain ⟨u,v,z⟩ := hit H ch (by simpa only [glue] using j) ends last
    exact ⟨(u,v),z⟩

end SquarePeg.GapTransfer
