import SquarePeg.JumpParents
import SquarePeg.DiagonalClamp

/-!
# From two actual long-gap limits to four families of contacts

Use one continuous real lift of the ordered parent parameters. The
limits may be distinct. Equality of the real tips is needed for the
additional localization of the two comparison points near one tip.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Exchange Hull Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} {T : Type*} [TopologicalSpace T]
  {b c d : T → ℝ} {p : T → ℂ} {s z : ℕ → T} {A H v : ℝ}

omit [TopologicalSpace T] in
theorem limits (e : LongBC a.k b c d p 0 s A v) :
    Tendsto (fun j => b (s j)+1) atTop (𝓝 A) ∧
    Tendsto (fun j => b (s j)+1-c (s j)) atTop (𝓝 0) ∧
    Tendsto (access a.k b c d p ∘ s) atTop (𝓝 v) := by
  have hb : Tendsto (fun j => b (s j)+1) atTop (𝓝 A) := by
    simpa only [sub_add_cancel] using e.atB.add_const 1
  refine ⟨hb, by simpa only [sub_self] using hb.sub e.atC, ?_⟩
  have ct := e.limit.sub (e.atD.sub e.atC)
  simpa only [Function.comp_def,phase,access,Int.cast_zero,sub_zero,add_sub_cancel_right,
    sub_self] using ct

variable [PreconnectedSpace T] {x y : ℤ}
  (f : Frame a.k b c d p)
  (ex : ∀ t, a.ρ (p t) < 0)
  (prev : ∀ t, a.k.χ (p t) (γ (b t)) - a.k.χ (p t) (γ (c t)) - 1/4 = 0)
  (diag : ∀ t, a.k.χ (p t) (γ (d t)) - a.k.χ (p t) (γ (c t)) - 1/8 = 0)
  (fx : ∀ t, a.k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
  (gy : ∀ t, a.k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)
  (sum : x+y = 0) (e : LongBC a.k b c d p 0 s A 0)

include f ex prev diag fx gy sum e

theorem neutral : Neutral a b c d p := by
  obtain ⟨l,r⟩ := f.neutral (n := 0) (q := 0) (by simpa using prev)
    (by simpa using diag) fx gy rfl rfl sum e.atC (g := s) (limits (a := a) e).1
  exact ⟨f,ex,prev,diag,by simpa [l] using fx, by simpa [r] using gy⟩

/-- All four conclusions use the very same two terms of the two sequences.
The length floor at half separation is independent of the comparison. -/
theorem four_tracks (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (e' : LongBC a.k b c d p 0 z H 1) :
    ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ n in atTop,
      ∀ j : Test, ∃ K, j.Track a (j.pair b c d (s n)) (j.pair b c d (z n)) δ r K := by
  obtain ⟨r,hr,go⟩ := (neutral f ex prev diag fx gy sum e).paired h miss
  refine ⟨r,hr,?_⟩
  intro δ d₀ d₁
  obtain ⟨t,ht,paired⟩ := go δ d₀ d₁
  obtain ⟨_,sl,al⟩ := limits (a := a) e
  obtain ⟨_,su,au⟩ := limits (a := a) e'
  filter_upwards [sl.eventually (gt_mem_nhds ht),su.eventually (gt_mem_nhds ht),
    (al.add sl).eventually (gt_mem_nhds (show (0:ℝ)+0 < 1/2 by norm_num)),
    au.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))]
    with n hl hu ll uu
  exact paired _ _ hl hu ll uu

end SquarePeg.SidePasting
