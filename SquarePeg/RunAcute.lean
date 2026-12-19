import SquarePeg.RunMarks

/-! Transport the second acute reading and the index at the right
vertex along actual G contacts, with no assumption about H. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test

variable {γ : ℝ → ℂ} {a : Sectors γ} {z : Plane} {K : Set Plane}
  (h : Calibrated a)
include h

theorem second_integer (c : IsConnected K) (s : K ⊆ hits a) :
    ∃ n : ℤ, ∀ z ∈ K, Test.GV.inside a z = n := by
  have cu := h.cont.comp (@continuous_fst ℝ ℝ _ _)
  have cv := h.cont.comp (@continuous_snd ℝ ℝ _ _)
  have cz := pred_cont h.cont
  have vz : ContinuousOn (fun z : Plane => a.ψ (γ z.2) (pred γ z)) K :=
    a.cont.comp (cv.prodMk cz).continuousOn
      (fun z m => ⟨mem_range_self _,(s m).2.ge,(target h (s m).1).zy.symm⟩)
  have vu : ContinuousOn (fun z : Plane => a.k.χ (γ z.2) (γ z.1)) K :=
    a.k.cont.comp (cv.prodMk cu).continuousOn
      (fun z m => ⟨a.on_curve (mem_range_self _),mem_range_self _,(target h (s m).1).xy.symm⟩)
  have cm : ContinuousOn (Test.GV.inside a) K :=
    (continuousOn_const.mul (vz.sub vu)).add continuousOn_const
  have m : ∀ z ∈ K, ∃ j : ℤ, Test.GV.inside a z = j := by
    intro z hz
    exact a.integral (Shot.GV (mem_range_self _) (mem_range_self _)
      (target h (s hz).1).xy) (s hz).2.ge
  have cn := near_cont cm (show (1:ℝ)/4 < 1/2 by norm_num) (by
    intro z hz
    obtain ⟨j,e⟩ := m z hz
    exact ⟨j,by rw [e]; norm_num⟩)
  obtain ⟨p,hp⟩ := c.nonempty
  exact ⟨near (Test.GV.inside a p),fun z hz =>
    (near_int m z hz).symm.trans (congrArg Int.cast (c.isPreconnected.constant cn hz hp))⟩

theorem angles (m : z ∈ hits a) (e : Test.G.inside a z = 0) (l : 0 < Test.G.span a z) :
    a.k.χ (pred γ z) (γ z.2) - a.k.χ (pred γ z) (γ z.1) = 1/4 + Test.GV.inside a z ∧
    a.k.χ (γ z.2) (γ z.1) - a.k.χ (γ z.2) (pred γ z) = 1/8 - Test.GV.inside a z := by
  have t := target h m.1
  have f := (a.boundary _).mp m.2
  have A := a.agree _ t.atX _ f t.zx.symm
  have B := a.agree _ t.atY _ f t.zy.symm
  obtain ⟨u,v⟩ := position h m.1 m.2
  have hg : gap a.k (γ z.2) (pred γ z) = Test.G.span a z := by
    rw [u,h.forward (by linarith) (by linarith [m.1.1]),add_sub_cancel_left]
  change -1 * (a.ψ (γ z.1) (pred γ z) - a.k.χ (γ z.1) (γ z.2)) + 1/8 = 0 at e
  have eq : Test.GV.inside a z =
      a.ψ (γ z.2) (pred γ z) - a.k.χ (γ z.2) (γ z.1) + 1/8 := by
    simp [Test.inside,Test.atPair,Test.sign,Test.X,Test.Y,Test.Z,Sectors.interior,pred]
  change gap a.k (γ z.2) (pred γ z) =
    -1 * (gap a.k (γ z.1) (γ z.2) - gap a.k (γ z.1) (pred γ z)) at hg
  unfold gap at hg
  constructor <;> linarith

end SquarePeg.SidePasting.Diagonal
