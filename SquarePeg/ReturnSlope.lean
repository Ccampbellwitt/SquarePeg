import SquarePeg.ApexTransfer

/-! # A single maximum replaces all later transfers

At any upper point whose height is at least m times its horizontal
distance from the end, the opposite arm must exceed a specified slope
somewhere beyond a slanted line. No regularity of either arm is used. -/

noncomputable section
namespace SquarePeg.Quadrant
open Set Support RelativePhase Exchange

/-- One actual point above a line through the end, and a bound on only
the part of J that can supply partners to its right. -/
def SlopeBlock (J : Circle → Prop) (x s : Circle → ℝ) (h r : ℝ) : Prop :=
  ∃ (w : Circle) (m : ℝ), 0 < m ∧ x w < r ∧ m * (r - x w) ≤ h - s w ∧
    ∀ j, J j → x w < x j + (h - s j) →
      (1 + m + m^2) * (h - s j) ≤ m^2 * (r - x j)

private theorem improves {J K : Circle → Prop} {x s : Circle → ℝ}
    {h r m X : ℝ} (step : ContactStep J K x s h)
    (cover : ∀ i, s i < h → J i ∨ K i) (mp : 0 < m)
    (bound : ∀ j, J j → X < x j + (h - s j) →
      (1 + m + m^2) * (h - s j) ≤ m^2 * (r - x j))
    {i : Circle} (xi : X ≤ x i) (gi : s i < h)
    (steep : m * (r - x i) ≤ h - s i) :
    ∃ k, X ≤ x k ∧ h - s i - m * (r - x i) < h - s k - m * (r - x k) := by
  have small (j : Circle) (jj : J j) (ahead : x i < x j + (h - s j)) :
      (1 + m) * (h - s j) < m * (h - s i) := by
    have t := bound j jj (xi.trans_lt ahead)
    have p := mul_lt_mul_of_pos_left ahead (pow_pos mp 2)
    have q := mul_le_mul_of_nonneg_left steep mp.le
    linarith only [t,p,q]
  have ki : K i := by
    rcases cover i gi with ji | ki
    · have bad := small i ji (by linarith)
      linarith
    exact ki
  obtain ⟨j,jj,k,ex,es,base⟩ := step i ki
  have sm := small j jj (by linarith)
  have lt : h - s j < h - s i := by
    by_contra! bad
    linarith [mul_le_mul_of_nonneg_left bad mp.le]
  exact ⟨k,by linarith,by linarith [congrArg (fun t : ℝ => m * t) ex]⟩

theorem SlopeBlock.exclude {J K : Circle → Prop} {x s : Circle → ℝ}
    {h r : ℝ} (test : SlopeBlock J x s h r)
    (step : ContactStep J K x s h) (cover : ∀ i, s i < h → J i ∨ K i)
    (cx : Continuous x) (cs : Continuous s) (side : ∀ i, x i ≤ r) : False := by
  obtain ⟨w,m,mp,xw,hw,bound⟩ := test
  let F := fun i => h - s i - m * (r - x i)
  have cf : Continuous F := by unfold F; fun_prop
  have ck : IsCompact {i | x w ≤ x i} := (isClosed_le continuous_const cx).isCompact
  obtain ⟨i,hi,best⟩ := ck.exists_isMaxOn ⟨w,le_refl (x w)⟩ cf.continuousOn
  obtain ⟨k,hk,imp⟩ := improves step cover mp bound (i := w) le_rfl
    (by linarith [mul_pos mp (sub_pos.mpr xw)]) hw
  have pos : 0 < F i := (lt_of_le_of_lt (sub_nonneg.mpr hw) imp).trans_le (best hk)
  dsimp only [F] at pos
  have gi : s i < h := by linarith [mul_nonneg mp.le (sub_nonneg.mpr (side i))]
  obtain ⟨v,hv,better⟩ := improves step cover mp bound (i := i) hi gi (by linarith)
  exact not_le.mpr better (best hv)

/-- Each end can use a different argument. -/
def ReturnTest (J : Circle → Prop) (x s : Circle → ℝ) (h r : ℝ) : Prop :=
  BlocksReturn J x s h r ∨ SlopeBlock J x s h r

theorem ReturnTest.exclude {J K : Circle → Prop} {x s : Circle → ℝ}
    {h r : ℝ} {o : Circle} (test : ReturnTest J x s h r)
    (step : ContactStep J K x s h) (apex : K o) (xo : x o = 0) (so : s o = 0)
    (top : ∀ i, 0 ≤ s i) (cover : ∀ i, s i < h → J i ∨ K i)
    (hp : 0 < h) (rp : 0 < r) (side : ∀ i, h * x i ≤ r * s i)
    (cx : Continuous x) (cs : Continuous s) (low : ∀ i, s i ≤ h) : False := by
  rcases test with steps|slope
  · exact steps.exclude step apex xo so top cover hp rp side
  apply slope.exclude step cover cx cs
  intro i
  apply le_of_mul_le_mul_left _ hp
  exact (side i).trans ((mul_le_mul_of_nonneg_left (low i) rp.le).trans_eq (mul_comm r h))

/-- Both orientations are excluded using geometric bounds on the
curve, the two supporting corners and the external winding implication. -/
theorem square_of_return_tests {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    {o b c : Circle} {h l r : ℝ}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (wind : ¬ HasCenteredSquare (range γ) → Essential ∅ (halfTest (phase γ ρ)))
    (ob : o ≠ b) (oc : o ≠ c) (bc : b ≠ c)
    (hb : CornerAt γ b) (hc : CornerAt γ c)
    (origin : γ o = 0) (bed : (γ b).im = -h) (ced : (γ c).im = -h)
    (hp : 0 < h) (lp : 0 < l) (rp : 0 < r)
    (base : ∀ i, -h ≤ (γ i).im) (top : ∀ i, (γ i).im ≤ 0)
    (west : ∀ i, h * (-(γ i).re) ≤ l * (-(γ i).im))
    (east : ∀ i, h * (γ i).re ≤ r * (-(γ i).im))
    (right : ReturnTest (OnOtherSide o b c) (fun i => (γ i).re) (fun i => -(γ i).im) h r)
    (left : ReturnTest (OnOtherSide o b c) (fun i => -(γ i).re) (fun i => -(γ i).im) h l) :
    HasCenteredSquare (range γ) := by
  by_contra miss
  have apex := same_at_mark ob oc bc
  have cover (i : Circle) (hi : -(γ i).im < h) :
      OnOtherSide o b c i ∨ OnSameSide o b c i := by
    have na : score o (b,c) ≠ 0 := left_ne_zero_of_mul (ne_of_gt apex)
    have ni : score i (b,c) ≠ 0 := by
      intro e
      rcases (score_zero (p := (b,c)) bc).mp e with eq|eq
      · change b = i at eq
        rw [← eq,bed] at hi
        linarith
      change c = i at eq
      rw [← eq,ced] at hi
      linarith
    exact lt_or_gt_of_ne (mul_ne_zero na ni)
  have above (i) := neg_nonneg.mpr (top i)
  have low (i) : -(γ i).im ≤ h := by linarith [base i]
  have cx := Complex.continuous_re.comp cg
  have cs := (Complex.continuous_im.comp cg).neg
  rcases partner_coverage d cg inj miss (wind miss) ob oc bc hb hc with f|f
  · exact right.exclude (contact_step_right d base f) apex (by simp [origin])
      (by simp [origin]) above cover hp rp east cx cs low
  · exact left.exclude (contact_step_left d base f) apex (by simp [origin])
      (by simp [origin]) above cover hp lp west cx.neg cs low

end SquarePeg.Quadrant
