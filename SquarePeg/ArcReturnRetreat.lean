import SquarePeg.ArcReturnBoxMaximum

/-! An asymmetric obstruction on each of the two arms at one common end. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool}

theorem record_shift (s : SplitSlab γ) {w : Circle} (sidepos : 0 < side b j w)
    (use : UsedNear γ ρ 1 b w) :
    ∃ a v : Circle, Inner ρ 1 (γ a) (γ v) ∧
      topPoint j (γ a,γ v) = γ w ∧
      (∃ l, side b j l < 0 ∧ γ l = lowPoint j (γ a,γ v)) ∧
      Shift ρ b j (γ w) (lowPoint j (γ a,γ v))
        (topPoint j (third (γ a) (γ v),fourth (γ a) (γ v)))
        (lowPoint j (third (γ a) (γ v),fourth (γ a) (γ v))) := by
  obtain ⟨⟨a,v⟩,d,i,e⟩ := use
  obtain ⟨h,t⟩ := shift_pair s d i
  obtain ⟨m,n⟩ := along_order d
  change a = w ∨ v = w at e
  change 0 < across b a at m
  change across b v < 0 at n
  cases j
  · change 0 < across b w at sidepos
    have eq := e.resolve_right (fun e => by rw [e] at n; linarith)
    subst w
    exact ⟨a,v,i,rfl,⟨v,n,rfl⟩,t⟩
  change 0 < -across b w at sidepos
  have eq := e.resolve_left (fun e => by rw [e] at m; linarith)
  subst w
  exact ⟨a,v,i,rfl,⟨a,neg_lt_zero.mpr m,rfl⟩,h⟩

/-- Measured from the chosen end, an earlier longitudinal coordinate has
greater transverse magnitude on the very same arm. The run lost exceeds
the transverse magnitude of the farther point. -/
def Retreat (γ : Circle → ℂ) (b j : Bool) (r : ℝ) :=
  ∃ l w : Circle, side b j l < 0 ∧ side b j w < 0 ∧
    sizeAt b (γ l) < r ∧ sizeAt b (γ w) < r ∧
    run b (γ w) + |(γ l).im| < run b (γ l) ∧ |(γ l).im| < |(γ w).im|

theorem forced_retreat (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (s : SplitSlab γ)
    {d : ℝ} (hd : d < 1)
    (use : ∀ w, py w ≠ 0 → d < toward b w → UsedNear γ ρ 1 b w)
    (j : Bool) {r : ℝ} (rp : 0 < r) : Retreat γ b j r := by
  have o := open_slab c pos bd s
  obtain ⟨δ,dp,small⟩ := short_pairs c cr bd o miss b j rp
  obtain ⟨ε,ep,near⟩ := near_cut c s inj b hd
  obtain ⟨w,sw,hw,best⟩ := local_record c s b j (lt_min dp ep)
  have u := use w (side_nonzero sw) (near w (hw.trans (min_le_right _ _)))
  obtain ⟨a,v,i,e,⟨l,sl,el⟩,st⟩ := record_shift s sw u
  have x : run b (γ l) < r := by
    rw [el]
    apply small _ (mem_range_self _) _ (mem_range_self _) i
    · rw [e,st.xr]
      linarith [st.high,st.low]
    rw [e]
    exact best.1.trans (min_le_left _ _)
  rw [← el] at st
  obtain ⟨_,⟨t,rfl⟩,g,h,k⟩ := record_drop c cr pos bd o st best
  have neg : side b j t < 0 := lt_of_not_ge (fun p =>
    (not_le.mpr (h.trans_le st.low)) ((side_sign s b j t).1 p))
  have ml : |(γ l).im| = -height b j (γ l) := (side_abs b j _).symm.trans (abs_of_nonpos st.low)
  have mt : |(γ t).im| = -height b j (γ t) :=
    (side_abs b j _).symm.trans (abs_of_neg (h.trans_le st.low))
  refine ⟨l,t,sl,neg,max_lt x ?_,max_lt ?_ ?_,?_,?_⟩ <;> linarith [st.low]

def EndCondition (γ : Circle → ℂ) (b : Bool) :=
  WideAt γ b ∨ ∃ (j : Bool) (r : ℝ), 0 < r ∧ ¬Retreat γ b j r

theorem square_of_split_ends (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : EndCondition γ true) (right : EndCondition γ false) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,d,h,all⟩ := near_coverage c inj cr pos bd miss (wrap miss) one_pos s
  have e : EndCondition γ b := by cases b <;> assumption
  rcases e with a|⟨j,r,p,n⟩
  · obtain ⟨v,n,t,m⟩ := a d h
    exact (not_le.mpr (narrow s (open_slab c pos bd s) (all v n t))) m
  exact n (forced_retreat c inj cr pos bd miss s h all j p)
end SquarePeg.ArcReturn
