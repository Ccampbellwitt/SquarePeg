import SquarePeg.ArcReturnWidth

/-! A geometric obstruction to interior placements at one prescribed
extent. All hypotheses refer to the boundary only. The predicates use
integer coefficients to keep the estimate exact. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool} {d k : ℝ}

-- X is distance from the chosen support. H is signed height with a
-- choice of vertical orientation. The height restrictions on negative
-- points are written in terms of their absolute height -H.
def AltBounds (d X H : ℝ) : Prop :=
  (X ≤ 5*d/8 → 200*H ≤ 31*d) ∧
  (11*d/25 ≤ X → X ≤ 5*d/8 → 40*H ≤ 3*d) ∧
  (X = 5*d/8 → 0 ≤ H → 3*d ≤ 100*H ∧ 25*H ≤ d) ∧
  (d/2 ≤ X → X ≤ 5*d/8 → H ≤ 0 →
    432*X-211*d ≤ 200*(-H) ∧ 200*(-H) ≤ 432*X-209*d) ∧
  (X ≤ 19*d/50 → 25*(-H) ≤ 4*d ∧ 100*(-H+2*X) ≤ 79*d)

def AltWindow (γ : Circle → ℂ) (b j : Bool) (d : ℝ) : Prop :=
  ∀ P ∈ range γ, AltBounds d (run b P) (height b j P)

theorem alt_bounds_incompatible {u v a e r t h g : ℝ} (dp : 0 < d)
    (mx : max u v = 5*d/8) (an : 0 ≤ a) (en : 0 ≤ e)
    (lower : AltBounds d u (-a)) (upper : AltBounds d v e)
    (up : AltBounds d r h) (dn : AltBounds d t g)
    (xr : r = v - (e+a)) (xt : t = u - (e+a))
    (hr : e+v-u < h) (ht : g < -a+v-u) : False := by
  obtain ⟨um,vm⟩ := max_le_iff.mp mx.le
  have rm : r ≤ 5*d/8 := by linarith
  rcases le_total v u with l|l
  · have eq : u = 5*d/8 := (max_eq_left l).symm.trans mx
    have lo := (lower.2.2.2.1 (by linarith) um (by linarith)).1
    have early : t ≤ 19*d/50 := by linarith
    linarith [(dn.2.2.2.2 early).1]
  have eq : v = 5*d/8 := (max_eq_right l).symm.trans mx
  obtain ⟨el,eu⟩ := upper.2.2.1 eq en
  have left : d/2 ≤ u := by linarith [up.1 rm]
  obtain ⟨al,au⟩ := lower.2.2.2.1 left um (by linarith)
  have small : r < 11*d/25 := by
    by_contra! big
    linarith [up.2.1 big rm]
  have late : 11*d/20 < u := by linarith
  have early : t ≤ 19*d/50 := by linarith
  linarith [(dn.2.2.2.2 early).2]

theorem alt_window_shift (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (w : AltWindow γ b j d) (dp : 0 < d)
    {P L R T : ℂ} (p : P ∈ range γ) (l : L ∈ range γ)
    (a : Shift ρ b j P L R T) (mx : max (run b L) (run b P) = 5*d/8) : False := by
  obtain ⟨H,hH,xH,yH⟩ := vertical_hit c pos bd a.rin b j
  obtain ⟨G,hG,xG,yG⟩ := vertical_hit c pos bd a.tin b (!j)
  have lo : height b j G < height b j T := by
    cases j <;> simpa [height] using yG
  apply alt_bounds_incompatible dp mx (neg_nonneg.mpr a.low) a.high
    (by rw [neg_neg]; exact w L l) (w P p) (w H hH) (w G hG)
  · linarith [a.xr]
  · linarith [a.xt]
  · linarith [a.yr]
  · linarith [a.yt]

theorem AltWindow.no_pair (w : AltWindow γ b j d) (dp : 0 < d)
    (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ)
    {p : Circle × Circle} (i : Directed b p)
    (h : Inner ρ k (γ p.1) (γ p.2))
    (mx : max (run b (γ p.1)) (run b (γ p.2)) = 5*d/8) : False := by
  obtain ⟨f,g⟩ := shift_pair s (a := p.1) (v := p.2) i h
  cases j
  · exact alt_window_shift c pos bd w dp (mem_range_self _) (mem_range_self _)
      g ((max_comm _ _).trans mx)
  exact alt_window_shift c pos bd w dp (mem_range_self _) (mem_range_self _) f mx

theorem AltWindow.no_extent (w : AltWindow γ b j d) (dp : 0 < d)
    (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ)
    {p : Circle × Circle} (i : Directed b p)
    (h : Inner ρ k (γ p.1) (γ p.2))
    (mx : extent γ b p = 5*d/8) : False := by
  have o := open_slab c pos bd s
  have u := narrow s o (show UsedNear γ ρ k b p.1 from ⟨p,i,h,.inl rfl⟩)
  have v := narrow s o (show UsedNear γ ρ k b p.2 from ⟨p,i,h,.inr rfl⟩)
  unfold extent sizeAt at mx
  rw [max_eq_left u.le,max_eq_left v.le] at mx
  exact w.no_pair dp c pos bd s i h mx

def AltEnd (γ : Circle → ℂ) (b : Bool) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (d : ℝ) (j : Bool), 0 < d ∧ d < δ ∧ AltWindow γ b j d

theorem AltEnd.excludes (w : AltEnd γ b) (c : Continuous γ)
    (inj : Function.Injective γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ)
    {m z : Circle} (h : Reaches γ ρ 1 b m z) : False := by
  obtain ⟨δ,hp,all⟩ := h.scales c inj s
  obtain ⟨d,j,dp,ds,a⟩ := w δ hp
  obtain ⟨p,i,f,eq⟩ := all (5*d/8) (by linarith) (by linarith)
  exact a.no_extent dp c pos bd s i f eq

theorem square_of_alternating_ends (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : AltEnd γ true) (right : AltEnd γ false) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,m,z,h⟩ := reach c inj cr bd miss (wrap miss) one_pos s (open_slab c pos bd s)
  have w : AltEnd γ b := by cases b <;> assumption
  exact w.excludes c inj pos bd s h

end SquarePeg.ArcReturn
