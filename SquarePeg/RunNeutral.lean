import SquarePeg.RunParents

/-!
# From the two neutral long-gap limits to strict retreat at every small scale

Use the same exterior parents, real lifts and labels as in
`four_tracks`. Bound the C lift only on each fixed positive-gap
slice. This bound is an explicit additional hypothesis.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Exchange Hull Filter Topology Diagonal

variable {γ : ℝ → ℂ} {a : Sectors γ} {T : Type*} [TopologicalSpace T]
  {b c d : T → ℝ} {p : T → ℂ} {s z : ℕ → T} {A H : ℝ}

def BoundedSlices (b c : T → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ l u : ℝ, ∀ w, b w + 1 - c w = t → c w ∈ Icc l u

theorem companion (f : Frame a.k b c d p) (t : T) :
    Test.atPair γ Test.G.W (Test.G.pair b c d t) = γ (d t) := by
  have e : Test.atPair γ Test.G.W (Test.G.pair b c d t) + p t =
      γ (c t) + γ (b t) := by
    rw [← Test.G.point f t]
    simp only [Test.atPair,Test.W,Test.Z,Test.pair,f.per (b t)]
    ring
  apply add_right_cancel (b := p t)
  rw [e,f.B,f.D]
  ring

variable [PreconnectedSpace T]

theorem Neutral.projected (f : Neutral a b c d p) (bound : BoundedSlices b c) :
    Projected a (range (Test.G.pair b c d)) := by
  refine ⟨isPreconnected_range (Test.G.pair_cont f.toFrame),?_,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact Test.G.pair_mem f.toFrame t (by linarith [(f.ord t).1])
  · rintro _ ⟨t,rfl⟩
    change a.ρ (Test.atPair γ Test.G.Z (Test.G.pair b c d t)) < 0
    rw [Test.G.point f.toFrame]
    exact f.exterior t
  · rintro _ ⟨t,rfl⟩
    exact ⟨d t,(companion f.toFrame t).symm⟩
  intro t ht
  obtain ⟨l,u,v⟩ := bound t ht
  refine ⟨l,u,?_⟩
  rintro _ ⟨w,rfl⟩
  exact v w

theorem Neutral.radial (f : Neutral a b c d p) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ)) (bound : BoundedSlices b c)
    (e : LongBC a.k b c d p 0 s A 0) (e' : LongBC a.k b c d p 0 z H 1)
    {u : ℝ} (cut : Short a u) : Family a u := by
  have P := f.projected bound
  obtain ⟨sb,sl,al⟩ := limits (a := a) e
  obtain ⟨zb,su,au⟩ := limits (a := a) e'
  have l : Tendsto (Test.G.pair b c d ∘ s) atTop (𝓝 (A,A)) := e.atC.prodMk_nhds sb
  have v : Tendsto (Test.G.pair b c d ∘ z) atTop (𝓝 (H,H)) := e'.atC.prodMk_nhds zb
  apply P.exact h miss P cut (fun n => mem_range_self (s n)) l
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

/-- For every sufficiently short strip there is one connected
family there working for the whole interval of small radii. The
family and the upper radius may depend on the strip. -/
theorem radial_families {x y : ℤ}
    (f : Frame a.k b c d p)
    (ex : ∀ t, a.ρ (p t) < 0)
    (prev : ∀ t, a.k.χ (p t) (γ (b t)) - a.k.χ (p t) (γ (c t)) - 1/4 = 0)
    (diag : ∀ t, a.k.χ (p t) (γ (d t)) - a.k.χ (p t) (γ (c t)) - 1/8 = 0)
    (fx : ∀ t, a.k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
    (gy : ∀ t, a.k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)
    (sum : x+y = 0) (e : LongBC a.k b c d p 0 s A 0)
    (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (e' : LongBC a.k b c d p 0 z H 1) (bound : BoundedSlices b c) :
    ∃ δ > 0, ∀ u : ℝ, 0 < u → u ≤ δ → Family a u := by
  obtain ⟨δ,cut⟩ := some_short h
  exact ⟨δ,cut.size,fun _ l r =>
    (neutral f ex prev diag fx gy sum e).radial h miss bound e e' (cut.mono l r)⟩

end SquarePeg.SidePasting
