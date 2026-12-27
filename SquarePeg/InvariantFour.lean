import SquarePeg.QuarterSelector
import SquarePeg.ProtectedMidpoint
import Mathlib.Topology.EMetricSpace.Paracompact

/-! # Alternating tests on ordered quadruples

A compact invariant family can be tested with functions on the ambient
product. An invariant continuum supplies separate zeros of the two
diagonal tests. A simultaneous zero is a stronger conclusion.
-/

noncomputable section
namespace SquarePeg.InvariantFour
open Set Exchange

abbrev Four := (ℂ × ℂ) × (ℂ × ℂ)

def rot (p : Four) : Four := ((p.1.2,p.2.1),(p.2.2,p.1.1))

theorem continuous_rot : Continuous rot := by
  unfold rot
  fun_prop

theorem rot_four (p : Four) : rot (rot (rot (rot p))) = p := rfl

variable {A S : Set Four} {G : Set ℂ}

/-- Extend a scalar test from the compact subtype, then alternate its
four translates. On the subtype the result equals four times the test. -/
theorem invariant_continuum (ca : IsCompact A) (stable : ∀ x ∈ A, rot x ∈ A)
    (zero : ∀ h : Four → ℝ, Continuous h → (∀ x, h (rot x) = - h x) →
      ∃ x ∈ A, h x = 0) :
    ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧ S ⊆ A ∧ ∀ x ∈ S, rot x ∈ S := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp ca
  let r : A → A := fun x => ⟨rot x.val, stable x.val x.property⟩
  have hr : Continuous r := (continuous_rot.comp continuous_subtype_val).subtype_mk _
  have four : ∀ x, r (r (r (r x))) = x := fun x => Subtype.ext (rot_four x.val)
  have hz : ∀ f : A → ℝ, Continuous f → (∀ x, f (r x) = -f x) →
      ∃ x ∈ (univ : Set A), f x = 0 := by
    intro f hf neg
    obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq ca.isClosed
      (⟨f,hf⟩ : ContinuousMap A ℝ)
    have eg (x : A) : g x.val = f x := ContinuousMap.ext_iff.mp hg x
    let h : Four → ℝ := fun p =>
      g p - g (rot p) + g (rot (rot p)) - g (rot (rot (rot p)))
    have ch : Continuous h := by
      have cg := g.continuous
      have c1 := cg.comp continuous_rot
      have c2 := c1.comp continuous_rot
      exact ((cg.sub c1).add c2).sub (c2.comp continuous_rot)
    have nh (p : Four) : h (rot p) = -h p := by
      unfold h
      rw [rot_four]
      ring
    obtain ⟨p,hp,ep⟩ := zero h ch nh
    let x : A := ⟨p,hp⟩
    refine ⟨x,mem_univ _,?_⟩
    change g x.val - g (r x).val + g (r (r x)).val - g (r (r (r x))).val = 0 at ep
    rw [eg,eg,eg,eg,neg (r (r x)),neg (r x),neg x] at ep
    linarith only [ep]
  obtain ⟨K,hK,cK,_,rk⟩ := Quarter.invariant_continuum r hr four isClosed_univ
    (fun _ _ => mem_univ _) hz
  refine ⟨Subtype.val '' K,hK.image continuous_subtype_val,
    cK.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨r x,rk x hx,rfl⟩

def firstDiag (p : Four) : ℂ := p.2.1 - p.1.1
def secondDiag (p : Four) : ℂ := p.2.2 - p.1.2

def dot (p : Four) : ℝ :=
  (firstDiag p).re * (secondDiag p).re + (firstDiag p).im * (secondDiag p).im

def imbalance (p : Four) : ℝ := ‖firstDiag p‖ ^ 2 - ‖secondDiag p‖ ^ 2

def Genuine (G : Set ℂ) (p : Four) : Prop :=
  p.1.1 ∈ G ∧ p.1.2 ∈ G ∧ p.2.1 ∈ G ∧ p.2.2 ∈ G ∧
  p.2.2 + p.1.2 = p.2.1 + p.1.1 ∧ p.1.1 ≠ p.2.2 ∧ p.1.2 ≠ p.2.1

theorem dot_rot (p : Four) : dot (rot p) = -dot p := by
  simp only [dot,firstDiag,secondDiag,rot,Complex.sub_re,Complex.sub_im]
  ring

theorem imbalance_rot (p : Four) : imbalance (rot p) = -imbalance p := by
  change ‖secondDiag p‖ ^ 2 - ‖p.1.1 - p.2.1‖ ^ 2 = -imbalance p
  rw [norm_sub_rev p.1.1 p.2.1]
  unfold imbalance firstDiag
  ring

private theorem alternating_zero (cs : IsConnected S) (rs : ∀ p ∈ S, rot p ∈ S)
    (f : Four → ℝ) (cf : Continuous f) (nf : ∀ p, f (rot p) = -f p) :
    ∃ p ∈ S, f p = 0 := by
  obtain ⟨p,hp⟩ := cs.nonempty
  rcases le_total (f p) 0 with h | h
  · exact cs.isPreconnected.intermediate_value hp (rs p hp) cf.continuousOn
      (show (0 : ℝ) ∈ Icc (f p) (f (rot p)) from ⟨h,by rw [nf]; linarith⟩)
  · exact cs.isPreconnected.intermediate_value (rs p hp) hp cf.continuousOn
      (show (0 : ℝ) ∈ Icc (f (rot p)) (f p) from ⟨by rw [nf]; linarith,h⟩)

/-- Separate witnesses on the very same continuum. -/
theorem diagonal_zeros (cs : IsConnected S) (rs : ∀ p ∈ S, rot p ∈ S) :
    (∃ p ∈ S, dot p = 0) ∧ (∃ p ∈ S, imbalance p = 0) := by
  exact ⟨alternating_zero cs rs dot (by unfold dot firstDiag secondDiag; fun_prop) dot_rot,
    alternating_zero cs rs imbalance (by unfold imbalance firstDiag secondDiag; fun_prop)
      imbalance_rot⟩

private theorem right_angle {v w : ℂ}
    (hd : v.re * w.re + v.im * w.im = 0) (he : ‖v‖ ^ 2 - ‖w‖ ^ 2 = 0) :
    w = Complex.I * v ∨ w = -(Complex.I * v) := by
  have h : ‖w - Complex.I * v‖ ^ 2 * ‖w + Complex.I * v‖ ^ 2 =
      (‖v‖ ^ 2 - ‖w‖ ^ 2)^2 + 4 * (v.re * w.re + v.im * w.im)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  rw [he,hd] at h
  have hz : ‖w - Complex.I * v‖ ^ 2 * ‖w + Complex.I * v‖ ^ 2 = 0 := by
    simpa using h
  rcases mul_eq_zero.mp hz with hm | hp
  · exact Or.inl (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hm)))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hp)))

theorem square_of_joint_zero {p : Four} (hp : Genuine G p)
    (hd : dot p = 0) (he : imbalance p = 0) : HasCenteredSquare G := by
  obtain ⟨ha,hb,hc,hd',hm,hne,_⟩ := hp
  have nz : firstDiag p ≠ 0 := by
    intro h
    have hw : secondDiag p = 0 := by
      unfold imbalance at he
      rw [h,norm_zero] at he
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [he] : ‖secondDiag p‖ ^ 2 = 0))
    have hac : p.2.1 = p.1.1 := sub_eq_zero.mp h
    have hdb : p.2.2 = p.1.2 := sub_eq_zero.mp hw
    rw [hac, ← hdb] at hm
    apply hne
    linear_combination -(1/2 : ℂ) * hm
  rcases right_angle (v := firstDiag p) (w := secondDiag p) hd he with h | h
  · exact square_of_centered_diagonals ha hb hc hd' nz h hm
  · have rev : p.1.2 - p.2.2 = Complex.I * firstDiag p := by
      rw [← neg_sub p.2.2 p.1.2, show p.2.2 - p.1.2 = -(Complex.I * firstDiag p) from h,
        neg_neg]
    exact square_of_centered_diagonals ha hd' hc hb nz rev ((add_comm _ _).trans hm)

/-- Opposite strict signs occur on each of the two zero sets. -/
theorem opposite_signs (cs : IsConnected S) (rs : ∀ p ∈ S, rot p ∈ S)
    (hg : ∀ p ∈ S, Genuine G p) (hn : ¬ HasCenteredSquare G) :
    (∃ p ∈ S, dot p = 0 ∧ 0 < imbalance p) ∧
    (∃ p ∈ S, dot p = 0 ∧ imbalance p < 0) ∧
    (∃ p ∈ S, imbalance p = 0 ∧ 0 < dot p) ∧
    (∃ p ∈ S, imbalance p = 0 ∧ dot p < 0) := by
  obtain ⟨⟨p,hp,dp⟩,⟨q,hq,eq⟩⟩ := diagonal_zeros cs rs
  have ep : imbalance p ≠ 0 := fun h => hn (square_of_joint_zero (hg p hp) dp h)
  have dq : dot q ≠ 0 := fun h => hn (square_of_joint_zero (hg q hq) h eq)
  have dr : dot (rot p) = 0 := by rw [dot_rot,dp,neg_zero]
  have er : imbalance (rot q) = 0 := by rw [imbalance_rot,eq,neg_zero]
  refine ⟨?_,?_,?_,?_⟩
  · rcases lt_or_gt_of_ne ep with h | h
    · exact ⟨rot p,rs p hp,dr,by rw [imbalance_rot]; linarith⟩
    · exact ⟨p,hp,dp,h⟩
  · rcases lt_or_gt_of_ne ep with h | h
    · exact ⟨p,hp,dp,h⟩
    · exact ⟨rot p,rs p hp,dr,by rw [imbalance_rot]; linarith⟩
  · rcases lt_or_gt_of_ne dq with h | h
    · exact ⟨rot q,rs q hq,er,by rw [dot_rot]; linarith⟩
    · exact ⟨q,hq,eq,h⟩
  · rcases lt_or_gt_of_ne dq with h | h
    · exact ⟨q,hq,eq,h⟩
    · exact ⟨rot q,rs q hq,er,by rw [dot_rot]; linarith⟩

end SquarePeg.InvariantFour
end
