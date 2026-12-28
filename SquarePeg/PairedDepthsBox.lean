import SquarePeg.PairedDepthsSector

/-! A common analytic certificate and boundary computations for the box. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G : ℝ → ℝ} {T x h D t a b L : ℝ}

def EscapesAt (f g F G : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ x D, armShift f T x D = 0 → 0 ≤ axisGap f g T x D →
    endGap f g T x D = 0 → ∀ u ∈ Ioc 0 (T-x),
      u*(T-x)/1000 ≤ potential F G T (T-u) D

theorem sector_cut (hf : InCone f) (hg : InCone g) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (ap : 0 < a) (ratio : 27/50*b ≤ a) (lp : 0 < L)
    (sector : ∀ z ∈ Ioc 0 L, a*z ≤ f z ∧ f z ≤ b*z)
    (tailConst : ∀ z, L ≤ z → f z = f L)
    {S : ℝ} (sp : 0 < S) : ∃ T ∈ Ioc 0 S, EscapesAt f g F G T := by
  obtain ⟨T,hT,m,mn,mv,support⟩ := support_with_slack (by norm_num : (0:ℝ) < 1/250)
    hg cg (lt_min sp (hf.2 _ lp).1)
  have tp := hT.1
  have top := le_min_iff.mp hT.2
  refine ⟨T,⟨tp,top.1⟩,?_⟩
  intro x D d out q u hu
  have rp := (south_is_real hf hg tp d q.le).2
  have lt : T-D ≤ L := by
    by_contra! n
    have p := tailConst (T-D) n.le
    unfold armShift at d
    linarith [(hf.2 _ rp).2,hu.1,hu.2,top.2]
  exact sector_shortening hf hg tp e j ap ratio
    (fun z zp zs => sector z ⟨zp,zs.trans lt⟩) mn mv support d out q hu.1.le hu.2

def ArmTest (f : ℝ → ℝ) : Prop :=
  (∀ z w, |f z - f w| ≤ |z-w|) ∨ RiseBound f ∨
    ∃ a b L : ℝ, 0 < a ∧ 27/50*b ≤ a ∧ 0 < L ∧
      (∀ z ∈ Ioc 0 L, a*z ≤ f z ∧ f z ≤ b*z) ∧ (∀ z, L ≤ z → f z = f L)

/-- The main analytic statement. This includes the universal quantifier
over all shifts and requires no inverse or minimizer selection. -/
theorem every_outgoing_shift (hf : InCone f) (hg : InCone g) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (test : ArmTest f) {S : ℝ} (sp : 0 < S) :
    ∃ T ∈ Ioc 0 S, EscapesAt f g F G T := by
  rcases test with lip|rise|⟨a,b,L,ap,rat,lp,sec,tail⟩
  · obtain ⟨T,hT,bound⟩ := all_shifts_cut hf hg cg e j lip sp
    refine ⟨T,hT,?_⟩
    intro x D d out q u hu
    have pos := mul_pos hu.1 (hu.1.trans_le hu.2)
    linarith only [pos,(bound x D d out q u hu).2]
  · obtain ⟨T,hT,bound⟩ := one_sided_cut hf hg cg e j rise sp
    refine ⟨T,hT,?_⟩
    intro x D d out q u hu
    have pos := mul_pos hu.1 (hu.1.trans_le hu.2)
    linarith only [pos,(bound x D d out q u hu).2]
  exact sector_cut hf hg cg e j ap rat lp sec tail sp

theorem boundary_zero_time (hf : InCone f) (hg : InCone g) (hn : 0 ≤ h)
    (stationary : armShift f 0 (0-h) D = 0) :
    D = 0 ∧ endGap f g 0 (0-h) D = h := by
  unfold armShift at stationary
  have n : D = 0 := by
    rcases le_or_gt (0-h-D) 0 with l|r
    · have i := hf.1 _ l
      have p : 0 ≤ D := by linarith [nonnegative_height hf (0-D)]
      linarith [hf.1 (0-D) (by linarith)]
    linarith [(hf.2 _ r).2,nonnegative_height hf (0-D)]
  refine ⟨n,?_⟩
  unfold endGap
  rw [hf.1 _ (by linarith),hg.1 _ (by linarith)]
  ring

theorem diagonal_face (hf : InCone f) (hg : InCone g) (tp : 0 < t) (D : ℝ) :
    armShift f t t D = D ∧ 0 < axisGap f g t t D ∧
      endGap f g t t D = -axisGap f g t t D := by
  unfold armShift axisGap endGap
  exact ⟨by ring,by linarith [nonnegative_height hf (t-D),(hg.2 t tp).1],by ring⟩

theorem wide_face (hf : InCone f) (hg : InCone g) (tn : 0 ≤ t)
    (tp : 0 < T) (top : t ≤ T) (d : armShift f t (t-2*T) D = 0) :
    0 < endGap f g t (t-2*T) D := by
  rcases tn.eq_or_lt with eq | p
  · subst t
    rw [(boundary_zero_time hf hg (show 0 ≤ 2*T by linarith) d).2]
    linarith
  exact (left_extension hf hg p (show t-2*T ≤ 0 by linarith) d).2.1

/-- The fixed point count and the topology are inputs to this implication. -/
theorem incompatible_index {k east chi : ℤ} (active : k ≠ 0)
    (nonneg : 0 ≤ k) (collar : k = east+1)
    (lefschetz : chi = 2+east) (connectedNoCavities : chi ≤ 1) : False := by
  omega

end SquarePeg.ArcReturn.PairedDepths
