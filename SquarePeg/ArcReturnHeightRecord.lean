import SquarePeg.ArcReturnSlabCoverage

/-! A height record on either arm forces a reversal on the other.
Coordinates can be reflected back and forth at either end. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence

/-- x is measured from the selected end, y towards the record arm. -/
def height (b j : Bool) (p : ℂ) := if j then (if b then p.im else -p.im)
  else -(if b then p.im else -p.im)

theorem run_c (b : Bool) : Continuous (run b) := by
  cases b
  · exact continuous_const.sub Complex.continuous_re
  exact Complex.continuous_re

theorem height_c (b j : Bool) : Continuous (height b j) := by
  unfold height; cases b <;> cases j <;> simp only [Bool.false_eq_true,if_true,if_false] <;> fun_prop

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {b j : Bool}

/-- The record point P, the other point L and their respective translates R,T. -/
structure Shift (ρ : ℂ → ℝ) (b j : Bool) (P L R T : ℂ) : Prop where
  high : 0 ≤ height b j P
  low : height b j L ≤ 0
  rin : 0 < ρ R
  tin : 0 < ρ T
  xr : run b R = run b P - (height b j P - height b j L)
  xt : run b T = run b L - (height b j P - height b j L)
  yr : height b j R = height b j P + (run b P - run b L)
  yt : height b j T = height b j L + (run b P - run b L)

theorem shift_pair (s : SplitSlab γ) {a v : Circle} (d : Directed b (a,v))
    (i : Inner ρ k (γ a) (γ v)) :
    Shift ρ b true (γ v) (γ a) (fourth (γ a) (γ v)) (third (γ a) (γ v)) ∧
    Shift ρ b false (γ a) (γ v) (third (γ a) (γ v)) (fourth (γ a) (γ v)) := by
  cases b
  · change py a < 0 ∧ 0 < py v at d
    have u := s.upper a d.1.le
    have t := s.lower v d.2.le
    refine ⟨⟨?_,?_,i.2.1,i.1,?_,?_,?_,?_⟩,⟨?_,?_,i.1,i.2.1,?_,?_,?_,?_⟩⟩ <;>
      simp [height,run,fourth,third] <;> linarith
  change 0 < py a ∧ py v < 0 at d
  have u := s.lower a d.1.le
  have t := s.upper v d.2.le
  refine ⟨⟨?_,?_,i.2.1,i.1,?_,?_,?_,?_⟩,⟨?_,?_,i.1,i.2.1,?_,?_,?_,?_⟩⟩ <;>
    simp [height,run,fourth,third] <;> linarith

theorem horizontal_hit (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) {Q : ℂ} (q : 0 < ρ Q) (b j : Bool) :
    ∃ P ∈ range γ, run b P < run b Q ∧ height b j P = height b j Q := by
  have nz (w) : 0 < ‖Q-γ w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
    (fun e => q.ne' ((bd _).mpr ⟨w,e.symm⟩)))
  cases b
  · obtain ⟨w,eq⟩ := direction_hit c pos bd q west
    have a := Exchange.radial (Q-γ w)
    rw [eq,west_val,mul_neg_one] at a
    have u := congrArg Complex.re a
    have v := congrArg Complex.im a
    simp at u v
    refine ⟨_,mem_range_self w,?_,?_⟩
    · simp only [run,Bool.false_eq_true,if_false]; linarith [nz w]
    cases j <;> simp [height] <;> linarith
  obtain ⟨w,eq⟩ := direction_hit c pos bd q 1
  have a := Exchange.radial (Q-γ w)
  rw [eq,Circle.coe_one,mul_one] at a
  have u := congrArg Complex.re a
  have v := congrArg Complex.im a
  simp at u v
  refine ⟨_,mem_range_self w,?_,?_⟩
  · simp only [run,if_true]; linarith [nz w]
  cases j <;> simp [height] <;> linarith

theorem run_in (o : OpenSlab ρ) {R : ℂ} (q : 0 < ρ R) (b : Bool) : 0 < run b R := by
  cases b <;> simp [run,(o R q).1,(o R q).2]

def Record (G : Set ℂ) (b j : Bool) (t : ℝ) (P : ℂ) :=
  run b P ≤ t ∧ ∀ W ∈ G, run b W ≤ t → height b j W ≤ t → height b j W ≤ height b j P

theorem record_drop (c : Continuous γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (o : OpenSlab ρ) {P L R T : ℂ}
    (a : Shift ρ b j P L R T) {t : ℝ} (f : Record (range γ) b j t P) :
    ∃ W ∈ range γ, run b W < run b L + height b j L ∧ height b j W < height b j L ∧
      -run b L ≤ height b j W := by
  have r := run_in o a.rin b
  have u := run_in o a.tin b
  have low : height b j R < t := by
    linarith [a.yr,a.xt,a.low,f.1]
  have P1 : height b j R < height b j P := by
    let F := fun q : ℂ => (0 < ρ q ∧ height b j q < t)
    have op : IsOpen {q | F q} := (isOpen_lt continuous_const cr).inter
      (isOpen_lt (height_c b j) continuous_const)
    let g := fun a : ℝ => R + (a:ℂ)*Complex.I
    have cg : Continuous g := continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)
    have x : (0:ℝ) ∈ g ⁻¹' {q | F q} := by
      change 0 < ρ (g 0) ∧ height b j (g 0) < t
      simpa [g] using And.intro a.rin low
    obtain ⟨δ,dp,d⟩ := Metric.isOpen_iff.mp (op.preimage cg) _ x
    let m := if b = j then δ/2 else -(δ/2)
    have mm : m ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      unfold m
      split <;> rw [abs_lt] <;> constructor <;> linarith
    have ux : run b (g m) = run b R := by cases b <;> simp [g,run]
    have uy : height b j R < height b j (g m) := by
      cases b <;> cases j <;> simp [m,g,height] <;> linarith
    have v : F (g m) := d mm
    obtain ⟨W,w,wx,wy⟩ := horizontal_hit c pos bd v.1 b j
    apply uy.trans_le
    rw [← wy]
    exact f.2 W w (by linarith [a.xr,a.high,a.low,f.1]) (by linarith [v.2])
  obtain ⟨W,w,wx,wy⟩ := horizontal_hit c pos bd a.tin b j
  exact ⟨W,w,by linarith [a.xt,a.high,a.low],
    by linarith [a.yt,a.yr],by linarith [a.xr,a.high,a.yt]⟩
end SquarePeg.ArcReturn
