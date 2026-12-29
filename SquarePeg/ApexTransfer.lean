import SquarePeg.PartnerCoverage
import SquarePeg.SuccessiveContacts

/-! # Excluding an apex transfer by testing subsequent contacts

The first bound concerns the part of the opposite arc at x ≤ 0.
Later steps need a bound only on the part beyond a slanted line.
The two orientations can use different bounds and different step counts. -/

noncomputable section
namespace SquarePeg.Quadrant
open Set Support RelativePhase Exchange

/-- A certificate for one orientation, with s measured down from the apex.
The last alternative uses the count-independent width bound. -/
def BlocksReturn (J : Circle → Prop) (x s : Circle → ℝ) (h r : ℝ) : Prop :=
  ∃ a b : ℝ, (∀ i, J i → x i ≤ 0 → h - s i ≤ a) ∧
    (∀ i, J i → h - a < x i + (h - s i) → h - s i ≤ b) ∧ 0 ≤ b ∧
    ((∃ n : ℕ, (n : ℝ) * b ≤ h - a ∧
      r * (a + n * b) ≤ h * (((n : ℝ) + 1) * (h - a) - n * ((n : ℝ) + 1) / 2 * b)) ∨
      (a < h ∧ b * (2 * r - (h - a)) ≤ (h - a)^2))

theorem BlocksReturn.exclude {J K : Circle → Prop} {x s : Circle → ℝ}
    {h r : ℝ} {o : Circle} (test : BlocksReturn J x s h r)
    (step : ContactStep J K x s h) (apex : K o) (xo : x o = 0) (so : s o = 0)
    (top : ∀ i, 0 ≤ s i) (cover : ∀ i, s i < h → J i ∨ K i)
    (hp : 0 < h) (rp : 0 < r) (side : ∀ i, h * x i ≤ r * s i) : False := by
  obtain ⟨a,b,left,tail,bn,block⟩ := test
  have bounds := successive_contact_bound step apex xo so top cover left tail bn hp rp side
  rcases block with ⟨n,room,bad⟩ | ⟨ah,bad⟩
  · exact not_le.mpr (bounds n room) bad
  · exact not_le.mpr (successive_contact_width hp rp ah bn bounds) bad

/-- Height one, half-width two. The left part may rise five eighths
above the base. Beyond x+d=3/8, the height d may still reach 1/24. -/
theorem pentagon_bounds {J : Circle → Prop} {x s : Circle → ℝ}
    (first : ∀ i, J i → x i ≤ 0 → 1 - s i ≤ 5/8)
    (tail : ∀ i, J i → 3/8 < x i + (1 - s i) → 1 - s i ≤ 1/24)
    (second : ∀ i, J i → 0 ≤ x i → 1 - s i ≤ 1/3) :
    BlocksReturn J x s 1 2 ∧ BlocksReturn J (fun i => -x i) s 1 2 := by
  constructor
  · refine ⟨5/8,1/24,first,?_,by norm_num,.inl ⟨6,by norm_num,by norm_num⟩⟩
    intro i ji hi
    exact tail i ji (by linarith)
  refine ⟨1/3,5/8,?_,?_,by norm_num,.inl ⟨0,by norm_num,by norm_num⟩⟩
  · intro i ji hi
    exact second i ji (neg_nonpos.mp hi)
  intro i ji _
  rcases le_total (x i) 0 with le|ge
  · exact first i ji le
  exact (second i ji ge).trans (by norm_num)

end SquarePeg.Quadrant
