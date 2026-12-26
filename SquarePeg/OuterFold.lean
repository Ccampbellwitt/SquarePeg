import SquarePeg.ComponentEnds

/-!
# NoExtra-compatible sign-incoherent realization / outer-fold exclusion

Nineteenth pass (December 24).  Pass 17 killed sign
coherence as a formalism over the constraints on `T`
alone, but its sine arc has the extra wall triple inside
both testing wings, so it violates `NoExtra`; pass 18
relocated the obstruction to an outer-fold extra wall
triple in the maximal component
(`maximalComponent_incoherent_outer_fold`): under
`NoExtra` an extra wall triple has first coordinate
outside `[b, A.r]` and second outside `[A.c, s]`, in one
of the four regions of pass 12.  This pass asks whether
that region restriction, with the fold it forces on both
coordinates, excludes sign incoherence, or whether a
genuine curve realizes `UnitPair + NoExtra` with a
sign-incoherent maximal component.

Pass criteria, stated in advance.  Close (exclusion):
outer-fold extra wall triple with opposite pivot
excursions impossible under `NoExtra` plus the package,
hence sign coherence of the maximal component.  Kill
(realization): explicit genuine `γ`, Jordan with the
normalized marks and `NoExtra`, whose maximal component
is sign-incoherent (square exclusion necessarily
failing).  Conditional: exact extra hypothesis named
and shown sufficient.

The abstract folded arc below is the regression test any
exclusion argument must beat: it is path-connected,
satisfies the parent order throughout, has wall slice
exactly the two wall parents and one extra triple in the
straddling outer region (`x < b`, `s < y`), both
coordinates fold, the `(x, y)` projection is injective,
and it is sign-incoherent with no `Only` subfamily.  So
the region restriction and the fold, as formalisms over
`T`, do not exclude incoherence.

Verdict: conditional.  No genuine realization and no
exclusion was obtained.  What is proved: a clean
subfamily -- first coordinates in `[b, A.r]`, or second
in `[A.c, s]` -- satisfies `Only` under `NoExtra`
(`only_of_fst_mem_Icc`, `only_of_snd_mem_Icc`), hence is
sign-coherent (`signCoherent_of_fst_mem_Icc`); so
incoherence requires every route between the wall
parents to fold in both coordinates, and the exact
missing input is branch pairing at the folds.  In box
normal form (`parent_equation_box`: pivot arc
`(1 - i) (p - d) / 2`, profiles `γ x = α + i φ`,
`γ y = ξ + i h`) the locus is the fibre product
`φ + ξ = 0` with pivot sign `α - h`, and `NoExtra` is
exactly `α ≠ h` at wing level points: a sign condition
on each wing branch that does not control pairing.
Computational profile search (paper-level, not Lean):
random piecewise-linear profiles readily give level
components with the wall parents separated in both
halves, but every such design found violated the exact
`NoExtra` sign condition at a wing level point (43
separated designs, none admissible; a second search
with more breakpoints found no admissible separated
design in 80000 trials), and random polygonal
perturbations of the pass-16 curve produced no
incoherent example before timeout.  Whether the sign
condition plus separated form `α(x) - h(y)` forces
coherent pairing in the box, and whether a genuine
curve realizes incoherence under `NoExtra`, remain
open.  Route (2), C4, and ROOT remain open.
-/

noncomputable section
namespace SquarePeg.OuterFold
open Set Real SidePasting Transport Mirror Nested
  ParentPath SignCoherence ComponentEnds
open scoped unitInterval

/-- Folded first coordinate: `b = 7/20` down to `1/4 < b`
at the extra triple, then up to `r = 9/20`. -/
def foldX (t : ℝ) : ℝ :=
  7 / 20 - t / 10 + 3 / 10 * max (t - 1) 0

/-- Folded second coordinate: `c = 11/20` up to
`3/4 > s = 13/20` at the extra triple, then down to
`s`. -/
def foldY (t : ℝ) : ℝ :=
  11 / 20 + t / 5 - 3 / 10 * max (t - 1) 0

/-- The folded arc: both coordinates fold at the extra
wall triple `t = 1`, pivot profile `sin (π t) / 4` with
opposite excursions on the two halves. -/
def foldArc (t : ℝ) : Triple :=
  (foldX t, foldY t, signProfile t)

def foldFamily : Set Triple := foldArc '' Icc 0 2

theorem foldX_of_le_one {t : ℝ} (ht : t ≤ 1) :
    foldX t = 7 / 20 - t / 10 := by
  unfold foldX
  rw [max_eq_right (by linarith)]
  ring

theorem foldX_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    foldX t = 1 / 20 + t / 5 := by
  unfold foldX
  rw [max_eq_left (by linarith)]
  ring

theorem foldY_of_le_one {t : ℝ} (ht : t ≤ 1) :
    foldY t = 11 / 20 + t / 5 := by
  unfold foldY
  rw [max_eq_right (by linarith)]
  ring

theorem foldY_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    foldY t = 17 / 20 - t / 10 := by
  unfold foldY
  rw [max_eq_left (by linarith)]
  ring

theorem foldArc_continuous : Continuous foldArc := by
  unfold foldArc foldX foldY signProfile
  fun_prop

theorem foldFamily_preconnected :
    IsPreconnected foldFamily :=
  isPreconnected_Icc.image _ foldArc_continuous.continuousOn

/-- The coordinate sum determines the parameter:
`x + y = 9/10 + t/10` on both branches, despite both
coordinates folding.  Hence the `(x, y)` projection is
injective on the arc, as on the genuine parent locus. -/
theorem foldArc_sum (t : ℝ) :
    (foldArc t).1 + (foldArc t).2.1 = 9 / 10 + t / 10 := by
  rcases le_or_lt t 1 with ht | ht
  · simp only [foldArc, foldX_of_le_one ht,
      foldY_of_le_one ht]
    ring
  · simp only [foldArc, foldX_of_one_le ht.le,
      foldY_of_one_le ht.le]
    ring

theorem foldArc_injective : Function.Injective foldArc := by
  intro a b h
  have hsum := foldArc_sum a
  have hsum' := foldArc_sum b
  rw [h] at hsum
  linarith

theorem foldArc_eq_of_fst_snd_eq {a b : Triple}
    (ha : a ∈ foldFamily) (hb : b ∈ foldFamily)
    (h1 : a.1 = b.1) (h2 : a.2.1 = b.2.1) : a = b := by
  obtain ⟨u, -, rfl⟩ := ha
  obtain ⟨v, -, rfl⟩ := hb
  have hsum := foldArc_sum u
  have hsum' := foldArc_sum v
  simp only [foldArc] at h1 h2 hsum hsum'
  have : u = v := by linarith
  rw [this]

/-- Both coordinates genuinely fold: first coordinate
dips below `b` and second rises above `s` at the extra
triple, as `NoExtra` forces. -/
theorem foldArc_values :
    foldArc 0 = (7 / 20, 11 / 20, 0) ∧
    foldArc 1 = (1 / 4, 3 / 4, 0) ∧
    foldArc 2 = (9 / 20, 13 / 20, 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [foldArc, foldX, foldY, signProfile] <;> norm_num
  have h2π : π * (2 : ℝ) = 2 * π := by ring
  simp [h2π, Real.sin_two_pi]

theorem foldX_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    1 / 4 ≤ foldX t ∧ foldX t ≤ 9 / 20 := by
  rcases le_or_lt t 1 with h | h
  · rw [foldX_of_le_one h]
    constructor <;> linarith [ht.1]
  · rw [foldX_of_one_le h.le]
    constructor <;> linarith [ht.2]

theorem foldY_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 2) :
    11 / 20 ≤ foldY t ∧ foldY t ≤ 3 / 4 := by
  rcases le_or_lt t 1 with h | h
  · rw [foldY_of_le_one h]
    constructor <;> linarith [ht.1]
  · rw [foldY_of_one_le h.le]
    constructor <;> linarith [ht.2]

theorem foldX_eq_quarter {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 2)
    (h : foldX t = 1 / 4) : t = 1 := by
  rcases le_or_lt t 1 with h1 | h1
  · rw [foldX_of_le_one h1] at h
    linarith
  · rw [foldX_of_one_le h1.le] at h
    linarith

theorem foldY_eq_three_quarter {t : ℝ}
    (_ht : t ∈ Icc (0 : ℝ) 2) (h : foldY t = 3 / 4) :
    t = 1 := by
  rcases le_or_lt t 1 with h1 | h1
  · rw [foldY_of_le_one h1] at h
    linarith
  · rw [foldY_of_one_le h1.le] at h
    linarith

/-- Parent order `p < x < y < p + 1` throughout.  The
boundary cases are exactly the fold point: `x = 1/4`
and `y = 3/4` only at `t = 1`, where the pivot
vanishes. -/
theorem foldFamily_order {a : Triple}
    (ha : a ∈ foldFamily) :
    a.2.2 < a.1 ∧ a.1 < a.2.1 ∧ a.2.1 < a.2.2 + 1 := by
  obtain ⟨t, ht, rfl⟩ := ha
  have hx := foldX_bounds ht
  have hy := foldY_bounds ht
  have hp := signProfile_abs_le t
  have hp1 : -(1 / 4) ≤ signProfile t :=
    neg_le_of_abs_le hp
  have hp2 : signProfile t ≤ 1 / 4 := le_of_abs_le hp
  refine ⟨?_, by simp only [foldArc]; linarith, ?_⟩
  · simp only [foldArc]
    by_contra hcon
    push_neg at hcon
    have hxe : foldX t = 1 / 4 := by linarith
    have ht1 : t = 1 := foldX_eq_quarter ht hxe
    rw [ht1] at hcon
    simp [signProfile, foldX] at hcon
    norm_num at hcon
  · simp only [foldArc]
    by_contra hcon
    push_neg at hcon
    have hye : foldY t = 3 / 4 := by linarith
    have ht1 : t = 1 := foldY_eq_three_quarter ht hye
    rw [ht1] at hcon
    simp [signProfile, foldY] at hcon
    norm_num at hcon

/-- Wall slice is exactly the two wall parents and the
extra triple `(1/4, 3/4, 0)`, which lies in the
straddling outer region `x < b`, `s < y` that `NoExtra`
permits. -/
theorem foldFamily_wall {a : Triple} (ha : a ∈ foldFamily)
    (hp : pivot a = 0) :
    a = (7 / 20, 11 / 20, 0) ∨ a = (1 / 4, 3 / 4, 0) ∨
      a = (9 / 20, 13 / 20, 0) := by
  obtain ⟨t, ht, rfl⟩ := ha
  have hsin : Real.sin (π * t) = 0 := by
    have h0 : signProfile t = 0 := hp
    unfold signProfile at h0
    linarith [h0]
  have ht01 : t = 0 ∨ t = 1 ∨ t = 2 := by
    rcases ht with ⟨ht0, ht2⟩
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · exact Or.inl rfl
    rcases eq_or_lt_of_le ht2 with rfl | ht2'
    · exact Or.inr (Or.inr rfl)
    by_cases h1 : t = 1
    · exact Or.inr (Or.inl h1)
    exfalso
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hpos : 0 < Real.sin (π * t) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos ht0')
          (by nlinarith [Real.pi_pos])
      rw [hsin] at hpos
      exact lt_irrefl 0 hpos
    · have h1' : Real.sin (π * t) =
          -Real.sin (π * (t - 1)) := by
        have he : π * t = π * (t - 1) + π := by ring
        rw [he, Real.sin_add_pi]
      have hpos : 0 < Real.sin (π * (t - 1)) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (by linarith))
          (by nlinarith [Real.pi_pos])
      linarith
  rcases ht01 with rfl | rfl | rfl
  · exact Or.inl foldArc_values.1
  · exact Or.inr (Or.inl foldArc_values.2.1)
  · exact Or.inr (Or.inr foldArc_values.2.2)

/-- No `Only` subfamily: the coordinate-sum projection
of any preconnected subfamily containing both wall
parents contains the extra triple's sum `1`, and sum
determines the parameter. -/
theorem foldFamily_no_only_subfamily {Q : Set Triple}
    (hQ : Q ⊆ foldFamily) (hc : IsPreconnected Q)
    (hleft : (7 / 20, 11 / 20, 0) ∈ Q)
    (hright : (9 / 20, 13 / 20, 0) ∈ Q) :
    ¬ Only Q (7 / 20) (9 / 20) (11 / 20) (13 / 20) 0 := by
  intro honly
  have hcont : Continuous
      (fun a : Triple => a.1 + a.2.1) :=
    continuous_fst.add (continuous_fst.comp continuous_snd)
  have hproj := hc.image _ hcont.continuousOn
  have hmid : (1 : ℝ) ∈
      (fun a : Triple => a.1 + a.2.1) '' Q :=
    hproj.Icc_subset (a := 9 / 10) (b := 11 / 10)
      ⟨_, hleft, by norm_num⟩
      ⟨_, hright, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨q, hqQ, hqsum⟩ := hmid
  obtain ⟨t, -, hqt⟩ := hQ hqQ
  have ht : t = 1 := by
    have hsum := foldArc_sum t
    rw [← hqt] at hqsum
    simp only [] at hqsum
    linarith
  have hq : q = (1 / 4, 3 / 4, 0) := by
    rw [← hqt, ht]
    exact foldArc_values.2.1
  rcases honly q hqQ (by rw [hq]; rfl) with h | h <;>
    rw [hq] at h <;> simp at h <;> norm_num at h

/-- Sign incoherence of the folded arc.  Upper half:
first-coordinate IVT forces a point with `x = 2/5`,
which occurs only at `t = 7/4`, where the pivot is
negative.  Lower half: second-coordinate IVT forces
`y = 3/5`, only at `t = 1/4`, where the pivot is
positive.  Together with the outer-region extra triple,
this kills outer-fold exclusion as a formalism over
`T`: the fold and the `NoExtra` region restriction do
not by themselves force coherence. -/
theorem foldFamily_not_signCoherent :
    ¬ SignCoherent foldFamily 0 := by
  rintro ⟨e, he, hpre⟩
  have hleft : (7 / 20, 11 / 20, 0) ∈
      foldFamily ∩ half pivot 0 e := by
    constructor
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, foldArc_values.1⟩
    · simp [half, pivot]
  have hright : (9 / 20, 13 / 20, 0) ∈
      foldFamily ∩ half pivot 0 e := by
    constructor
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, foldArc_values.2.2⟩
    · simp [half, pivot]
  rcases he with rfl | rfl
  · have hproj : IsPreconnected
        (Prod.fst '' (foldFamily ∩ half pivot 0 1)) :=
      hpre.image _ continuous_fst.continuousOn
    have hmid : (2 / 5 : ℝ) ∈
        Prod.fst '' (foldFamily ∩ half pivot 0 1) :=
      hproj.Icc_subset ⟨_, hleft, rfl⟩ ⟨_, hright, rfl⟩
        ⟨by norm_num, by norm_num⟩
    obtain ⟨a, ⟨haF, haH⟩, ha1⟩ := hmid
    obtain ⟨t, ht, hat⟩ := haF
    have ht74 : t = 7 / 4 := by
      have hx : foldX t = 2 / 5 := by
        have := congrArg Prod.fst hat
        simp only [foldArc] at this
        rw [ha1] at this
        exact this
      rcases le_or_lt t 1 with h | h
      · rw [foldX_of_le_one h] at hx
        linarith [ht.1]
      · rw [foldX_of_one_le h.le] at hx
        linarith
    have hpiv : pivot a < 0 := by
      rw [← hat, ht74]
      show signProfile (7 / 4 : ℝ) < 0
      unfold signProfile
      have he : π * (7 / 4 : ℝ) = π * (3 / 4) + π := by
        ring
      rw [he, Real.sin_add_pi]
      have hpos : 0 < Real.sin (π * (3 / 4 : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (by norm_num))
          (by nlinarith [Real.pi_pos])
      linarith
    simp only [half, mem_setOf_eq] at haH
    simp only [pivot] at haH hpiv
    linarith
  · have hproj : IsPreconnected
        ((fun a : Triple => a.2.1) ''
          (foldFamily ∩ half pivot 0 (-1))) :=
      hpre.image _
        (continuous_fst.comp continuous_snd).continuousOn
    have hmid : (3 / 5 : ℝ) ∈
        (fun a : Triple => a.2.1) ''
          (foldFamily ∩ half pivot 0 (-1)) :=
      hproj.Icc_subset ⟨_, hleft, rfl⟩ ⟨_, hright, rfl⟩
        ⟨by norm_num, by norm_num⟩
    obtain ⟨a, ⟨haF, haH⟩, ha1⟩ := hmid
    obtain ⟨t, ht, hat⟩ := haF
    have ht14 : t = 1 / 4 := by
      have hy : foldY t = 3 / 5 := by
        have := congrArg (fun a : Triple => a.2.1) hat
        simp only [foldArc] at this
        change a.2.1 = 3 / 5 at ha1
        rw [ha1] at this
        exact this
      rcases le_or_lt t 1 with h | h
      · rw [foldY_of_le_one h] at hy
        linarith
      · rw [foldY_of_one_le h.le] at hy
        linarith [ht.2]
    have hpiv : 0 < pivot a := by
      rw [← hat, ht14]
      show 0 < signProfile (1 / 4 : ℝ)
      unfold signProfile
      have hpos : 0 < Real.sin (π * (1 / 4 : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi
          (mul_pos Real.pi_pos (by norm_num))
          (by nlinarith [Real.pi_pos])
      linarith
    simp only [half, mem_setOf_eq] at haH
    simp only [pivot] at haH hpiv
    linarith

/-- Conditional coherence, sharp form: a subfamily whose
first coordinates stay in the testing interval `[b, A.r]`
cannot contain an extra wall triple under `NoExtra`
(pass 12 location), so `Only` holds for it.  Incoherence
therefore requires every route between the wall parents
to fold in the first coordinate; symmetrically for the
second.  This is the exact extra hypothesis -- a clean
arc -- that `NoExtra` alone does not supply. -/
theorem only_of_fst_mem_Icc {A : Reading} {k : Sectors A.γ}
    {b s d : ℝ} {T Q : Set Triple}
    (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hQ : Q ⊆ T)
    (hx : ∀ t ∈ Q, t.1 ∈ Icc b A.r) :
    Only Q b A.r A.c s d := by
  intro t ht hp
  by_cases h1 : t = (b, A.c, d)
  · exact Or.inl h1
  by_cases h2 : t = (A.r, s, d)
  · exact Or.inr h2
  exfalso
  obtain ⟨x, y, p⟩ := t
  simp only [Nested.pivot] at hp
  subst hp
  obtain ⟨hx' | hx', -⟩ :=
    FailureDescent.extra_triple_location_of_noExtra u n
      (hQ ht) h1 h2
  · have := hx _ ht
    simp only [mem_Icc] at this
    linarith
  · have := hx _ ht
    simp only [mem_Icc] at this
    linarith

/-- Symmetric clean-arc condition in the second
coordinate. -/
theorem only_of_snd_mem_Icc {A : Reading} {k : Sectors A.γ}
    {b s d : ℝ} {T Q : Set Triple}
    (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hQ : Q ⊆ T)
    (hy : ∀ t ∈ Q, t.2.1 ∈ Icc A.c s) :
    Only Q b A.r A.c s d := by
  intro t ht hp
  by_cases h1 : t = (b, A.c, d)
  · exact Or.inl h1
  by_cases h2 : t = (A.r, s, d)
  · exact Or.inr h2
  exfalso
  obtain ⟨x, y, p⟩ := t
  simp only [Nested.pivot] at hp
  subst hp
  obtain ⟨-, hy' | hy'⟩ :=
    FailureDescent.extra_triple_location_of_noExtra u n
      (hQ ht) h1 h2
  · have := hy _ ht
    simp only [mem_Icc] at this
    linarith
  · have := hy _ ht
    simp only [mem_Icc] at this
    linarith

/-- A clean subfamily (first coordinates in `[b, A.r]`)
containing both wall parents is sign-coherent under
`NoExtra`: the common half exists.  Hence sign
incoherence of the maximal component implies no clean
subfamily exists -- branch pairing, not the fold itself,
is the obstruction. -/
theorem signCoherent_of_fst_mem_Icc {A : Reading}
    {k : Sectors A.γ} {b s d : ℝ} {T Q : Set Triple}
    (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hQ : Q ⊆ T) (hpre : IsPreconnected Q)
    (hleft : (b, A.c, d) ∈ Q) (hright : (A.r, s, d) ∈ Q)
    (hx : ∀ t ∈ Q, t.1 ∈ Icc b A.r) :
    SignCoherent Q d := by
  have uQ : UnitPair A k b s d Q :=
    ⟨u.calibrated,
      ⟨hpre, fun t ht => u.parents.2 t (hQ ht)⟩,
      hleft, hright, u.origin, u.one, u.br, u.cs⟩
  exact signCoherent_of_only uQ
    (only_of_fst_mem_Icc u n hQ hx)

/-- Box normal form of the parent equation.  With pivot
arc `γ p = (1 - i) (p - d) / 2` and profiles
`γ x = α + i φ`, `γ y = ξ + i h`, the parent equation
is exactly the fibre-product condition `φ + ξ = 0` with
pivot displacement `p - d = α - h`.  Hence in a box
with disjoint parameter intervals the locus is the
level set of the two profiles `φ`, `-ξ`, pivot sign is
the sign of `α - h` on it, and `NoExtra` is exactly
`α ≠ h` at level points with `x ∈ (b, A.r)` or
`y ∈ (A.c, s)` (away from the wall parents): a sign
condition on each wing branch that does not control how
branches pair at profile folds. -/
theorem parent_equation_box {α φ ξ h p d : ℝ} :
    (ξ + h * Complex.I) - (1 - Complex.I) * (p - d) / 2 =
        Complex.I * ((α + φ * Complex.I) -
          (1 - Complex.I) * (p - d) / 2) ↔
      φ + ξ = 0 ∧ p - d = α - h := by
  constructor
  · intro heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp [Complex.ext_iff] at hre him
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    apply Complex.ext <;> simp <;> linarith

end SquarePeg.OuterFold
end
