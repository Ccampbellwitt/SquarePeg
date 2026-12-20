import SquarePeg.RunLinked

/-!
# The two orders on one family

The common family can leave the short strip. Within that strip each
order realizes every sufficiently small running radius with strict
retreat. A single chord bound at half span works for all strip widths.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Exchange Hull Filter Topology Diagonal

variable {γ : ℝ → ℂ} {a : Sectors γ} {T : Type*} [TopologicalSpace T]
  {b c d : T → ℝ} {p : T → ℂ} {s z : ℕ → T} {A H : ℝ}

variable [PreconnectedSpace T]

theorem Neutral.whole (f : Neutral a b c d p) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ)) (bound : BoundedSlices b c)
    (e : LongBC a.k b c d p 0 s A 0) (e' : LongBC a.k b c d p 0 z H 1)
    {u L : ℝ} (cut : Short a u) (fl : Floor a L) : ∃ K, Whole a u A H L K := by
  have P := f.projected bound
  obtain ⟨sb,sl,al⟩ := limits (a := a) e
  obtain ⟨zb,su,au⟩ := limits (a := a) e'
  have l : Tendsto (Test.G.pair b c d ∘ s) atTop (𝓝 (A,A)) := e.atC.prodMk_nhds sb
  have v : Tendsto (Test.G.pair b c d ∘ z) atTop (𝓝 (H,H)) := e'.atC.prodMk_nhds zb
  apply P.whole h miss cut fl (fun n => mem_range_self (s n)) l
    (fun n => mem_range_self (z n)) v
  · filter_upwards [(al.add sl).eventually (gt_mem_nhds
      (show (0:ℝ)+0 < 1/2 by norm_num))] with n hn
    simp only [Function.comp_apply,f.levels h,Test.sign,show (-1 : ℝ) ≠ 1 by norm_num,if_false]
    change access a.k b c d p (s n) + (b (s n) + 1 - c (s n)) < 1/2 at hn
    linarith
  filter_upwards [(au.add su).eventually (lt_mem_nhds
    (show (1:ℝ)/2 < 1+0 by norm_num))] with n hn
  simp only [Function.comp_apply,f.levels h,Test.sign,show (-1 : ℝ) ≠ 1 by norm_num,if_false]
  change 1/2 < access a.k b c d p (z n) + (b (z n) + 1 - c (z n)) at hn
  linarith

theorem two_orders {x y : ℤ}
    (f : Frame a.k b c d p)
    (ex : ∀ t, a.ρ (p t) < 0)
    (prev : ∀ t, a.k.χ (p t) (γ (b t)) - a.k.χ (p t) (γ (c t)) - 1/4 = 0)
    (diag : ∀ t, a.k.χ (p t) (γ (d t)) - a.k.χ (p t) (γ (c t)) - 1/8 = 0)
    (fx : ∀ t, a.k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
    (gy : ∀ t, a.k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)
    (sum : x+y = 0) (e : LongBC a.k b c d p 0 s A 0)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (e' : LongBC a.k b c d p 0 z H 1) (bound : BoundedSlices b c) :
    ∃ L > 0, ∃ δ > 0, ∀ u : ℝ, 0 < u → u ≤ δ → ∃ K, Whole a u A H L K := by
  obtain ⟨L,l,fl⟩ := floor_exists h
  obtain ⟨δ,cut⟩ := some_short h
  exact ⟨L,l,δ,cut.size,fun _ l r =>
    (neutral f ex prev diag fx gy sum e).whole h miss bound e e' (cut.mono l r) fl⟩

end SquarePeg.SidePasting
