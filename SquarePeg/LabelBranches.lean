import SquarePeg.DiagonalContact

/-!
# Exploiting the single-label and reflection-interface branches

`DiagonalContact.separates_label_dichotomy` splits the
short-return barrier into a single-label branch and a
direct--swap interface branch unwinding to a reflection
relation.  This module tests both branches against the rest
of the package (`Only`, opposite wing signs, `NoExtra`).

1. **Single label = one parameter interval.**  If the barrier
   is carried by one label, it is exactly the image of a
   compact parameter interval inside one open testing arc
   (`single_label_arcA_interval` and siblings), with curve
   norm `≤ 1/√2` throughout and the wing sign of that arc
   constant on it.  The opposite wing sign lives on the other
   arc and is untouched: opposite-signs does not force an
   interface, and `Only` (a condition on parent triples)
   receives no triple from the barrier.  The extra input that
   would make a direct label pay off is a sign change of the
   prediction height `ρ (P * γ y)` on the arc: that forces
   prediction contacts `P * γ y ∈ range γ`, three corners of
   a square whose fourth corner `i * γ y` is exactly what
   `NoExtra` excludes (`prediction_contact_left`).

2. **Reflection interface = isosceles trapezoid, not a
   parent.**  The reflection relation is an antiholomorphic
   involution pairing the testing-arc endpoints, so the pair
   plus endpoints form an isosceles trapezoid with parallel
   sides (`reflect_trapezoid`); cross-arc pairs are
   automatically distinct points, same-arc pairs are distinct
   or axis-fixed.  `NoExtra` excludes exactly the
   quarter-turn upgrade of the pair.  No parent triple,
   descent, or square follows, and pairs cannot compose:
   a point with both a same-arc and a cross-arc partner
   would give the forbidden quarter-turn pair, so interface
   pairs form a partial matching
   (`not_left_both_reflection_partners`).  Moreover the same-arc
   reflection existentials as originally stated are vacuous:
   each testing arc joins a point to its reflection, so it
   crosses the reflection axis (`reflection_left_axis_exists`,
   `reflection_right_axis_exists`) with no barrier at all.
   The real content of the interface branch is the interface
   point and its norm bound `‖γ y‖ ≤ 1/√2`, recorded in
   `separates_label_dichotomy'`.  Swap-invariance of the
   barrier would make every single-label point an interface
   point (`reflection_of_swap_invariant_single_label`), and
   constant sub-unit barrier norm is impossible in any
   single label (`single_label_arcA_constant_norm_false`
   and siblings): radius variation is the escape.

3. **Both branches are consistent at the label level.**
   Abstract `Blocks` + label-cover models realize the
   single-label branch and the interface branch, with an
   abstract `Only` family and opposite wing signs adjoined,
   so label combinatorics plus those formal conditions alone
   exclude neither branch (`label_branches_consistent`).
   These models are not claimed `Return`-realizable.

C4/ROOT remain open.
-/

noncomputable section
namespace SquarePeg.LabelBranches
open Set Real Transport Mirror Encounter DiagonalContact SidePasting AlignedIncidence
open scoped ComplexConjugate unitInterval

/-! ### Reflection algebra -/

/-- Reflection across the line through the origin at half the
argument of `c`: `z ↦ c * conj z`.  The three interface
relations are `reflect A.R`, `reflect (-A.R)`, and
`reflect (i * A.R)`. -/
def reflect (c z : ℂ) : ℂ := c * conj z

theorem mul_conj_self {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  norm_num

theorem reflect_reflect {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    reflect c (reflect c z) = z := by
  simp only [reflect, map_mul, RCLike.conj_conj]
  linear_combination z * mul_conj_self hc

theorem norm_reflect {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    ‖reflect c z‖ = ‖z‖ := by
  simp [reflect, hc]

theorem dist_reflect {c : ℂ} (hc : ‖c‖ = 1) (z w : ℂ) :
    dist (reflect c z) (reflect c w) = dist z w := by
  have h : reflect c z - reflect c w = c * conj (z - w) := by
    simp [reflect, mul_sub]
  rw [dist_eq_norm, dist_eq_norm, h, norm_mul, hc, one_mul,
    RCLike.norm_conj]

/-- The midpoint of a reflection pair is axis-fixed and the
difference is anti-fixed. -/
theorem reflect_midpoint {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    reflect c ((z + reflect c z) / 2) = (z + reflect c z) / 2 ∧
    reflect c (z - reflect c z) = -(z - reflect c z) := by
  constructor
  · simp only [reflect, map_div₀, map_add, map_mul,
      RCLike.conj_conj, map_ofNat]
    linear_combination (z / 2) * mul_conj_self hc
  · simp only [reflect, map_sub, map_mul, RCLike.conj_conj]
    linear_combination (-z) * mul_conj_self hc

/-- Two anti-fixed vectors for the same reflection are real
multiples of each other: reflection-pair segments are
parallel to the endpoint segment. -/
theorem exists_real_mul_of_reflect_neg {c w₁ w₂ : ℂ} (hc : ‖c‖ = 1)
    (h₁ : reflect c w₁ = -w₁) (h₂ : reflect c w₂ = -w₂)
    (hw₂ : w₂ ≠ 0) : ∃ t : ℝ, w₁ = t * w₂ := by
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at hc
    simp at hc
  have hconj : ∀ w : ℂ, reflect c w = -w → conj w = -w / c := by
    intro w hw
    have : c * conj w = -w := hw
    field_simp
    linear_combination this
  refine ⟨(w₁ / w₂).re, ?_⟩
  have hratio : conj (w₁ / w₂) = w₁ / w₂ := by
    rw [map_div₀, hconj w₁ h₁, hconj w₂ h₂]
    field_simp
    ring
  have him : (w₁ / w₂).im = 0 := by
    have := congrArg Complex.im hratio
    simp only [Complex.conj_im] at this
    linarith
  have hreal : w₁ / w₂ = ((w₁ / w₂).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [← hreal]
  field_simp

/-- Isosceles trapezoid: a reflection pair together with an
endpoint pair swapped by the same reflection has equal legs,
equal diagonals, and parallel sides. -/
theorem reflect_trapezoid {c a z : ℂ} (hc : ‖c‖ = 1)
    (ha : reflect c a ≠ a) :
    dist z a = dist (reflect c z) (reflect c a) ∧
    dist z (reflect c a) = dist (reflect c z) a ∧
    ∃ t : ℝ, reflect c z - z = t * (reflect c a - a) := by
  refine ⟨(dist_reflect hc z a).symm, ?_, ?_⟩
  · rw [← dist_reflect hc z (reflect c a), reflect_reflect hc]
  · have h1 : reflect c (reflect c z - z) = -(reflect c z - z) := by
      have := (reflect_midpoint hc z).2
      rw [show reflect c z - z = -(z - reflect c z) by ring]
      simp only [reflect, map_neg] at this ⊢
      rw [mul_neg, this]
    have h2 : reflect c (reflect c a - a) = -(reflect c a - a) := by
      have := (reflect_midpoint hc a).2
      rw [show reflect c a - a = -(a - reflect c a) by ring]
      simp only [reflect, map_neg] at this ⊢
      rw [mul_neg, this]
    exact exists_real_mul_of_reflect_neg hc h1 h2
      (sub_ne_zero.mpr ha)

/-! ### Single label: parameter interval

A connected compact set carried by one injective arc
parametrization is the image of a compact parameter interval.
The proof splits the arc at a hypothetical missing parameter
and contradicts connectedness against the two closed halves,
reusing `DiagonalContact.subset_of_connected_cover_disjoint`. -/

theorem eq_image_Icc_of_connected_subset_image {f : ℝ → ℂ}
    {K : Set ℂ} {lo hi : ℝ} (hf : Continuous f)
    (hinj : InjOn f (Icc lo hi)) (hKc : IsCompact K)
    (hKconn : IsConnected K) (hne : K.Nonempty)
    (hsub : K ⊆ f '' Icc lo hi) :
    ∃ y1 y2 : ℝ, y1 ∈ Icc lo hi ∧ y2 ∈ Icc lo hi ∧ y1 ≤ y2 ∧
      K = f '' Icc y1 y2 := by
  set Y : Set ℝ := Icc lo hi ∩ f ⁻¹' K with hY
  have hYcompact : IsCompact Y :=
    isCompact_Icc.inter_right (hKc.isClosed.preimage hf)
  have hYne : Y.Nonempty := by
    obtain ⟨x, hxK⟩ := hne
    obtain ⟨y, hy, rfl⟩ := hsub hxK
    exact ⟨y, hy, hxK⟩
  obtain ⟨y1, hy1Y, hy1⟩ :=
    hYcompact.exists_isMinOn hYne continuous_id.continuousOn
  obtain ⟨y2, hy2Y, hy2⟩ :=
    hYcompact.exists_isMaxOn hYne continuous_id.continuousOn
  have hIccY : Icc y1 y2 ⊆ Y := by
    intro y hy
    by_contra hyY
    have hylohi : y ∈ Icc lo hi :=
      ⟨le_trans hy1Y.1.1 hy.1, le_trans hy.2 hy2Y.1.2⟩
    have hfy : f y ∉ K := fun h => hyY ⟨hylohi, h⟩
    have hy1y : y1 < y := lt_of_le_of_ne hy.1 (fun h => by
      rw [← h] at hyY; exact hyY hy1Y)
    have hyy2 : y < y2 := lt_of_le_of_ne hy.2 (fun h => by
      rw [h] at hyY; exact hyY hy2Y)
    have hcover : K ⊆ f '' Icc lo y ∪ f '' Icc y hi := by
      intro x hxK
      obtain ⟨z, hz, rfl⟩ := hsub hxK
      rcases le_or_lt z y with h | h
      · exact Or.inl ⟨z, ⟨hz.1, h⟩, rfl⟩
      · exact Or.inr ⟨z, ⟨h.le, hz.2⟩, rfl⟩
    have hdisj : Disjoint (K ∩ f '' Icc lo y)
        (K ∩ f '' Icc y hi) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨hxK, z, hz, rfl⟩ ⟨-, z', hz', hzz'⟩
      have hzz : z = z' := hinj ⟨hz.1, le_trans hz.2 hylohi.2⟩
        ⟨le_trans hylohi.1 hz'.1, hz'.2⟩ hzz'.symm
      have : z = y := le_antisymm hz.2 (hzz ▸ hz'.1)
      exact hfy (this ▸ hxK)
    rcases subset_of_connected_cover_disjoint hKconn hcover
        (isCompact_Icc.image hf).isClosed
        (isCompact_Icc.image hf).isClosed hdisj with h | h
    · obtain ⟨z, hz, hzz⟩ := h hy2Y.2
      have : z = y2 := hinj ⟨hz.1, le_trans hz.2 hylohi.2⟩
        hy2Y.1 hzz
      linarith [hz.2]
    · obtain ⟨z, hz, hzz⟩ := h hy1Y.2
      have : z = y1 := hinj ⟨le_trans hylohi.1 hz.1, hz.2⟩
        hy1Y.1 hzz
      linarith [hz.1]
  refine ⟨y1, y2, hy1Y.1, hy2Y.1, hy1 hy2Y, ?_⟩
  apply subset_antisymm
  · intro x hxK
    obtain ⟨y, hy, rfl⟩ := hsub hxK
    exact ⟨y, ⟨hy1 ⟨hy, hxK⟩, hy2 ⟨hy, hxK⟩⟩, rfl⟩
  · rintro x ⟨y, hy, rfl⟩
    exact (hIccY hy).2

variable {A : Reading} {k : Sectors A.γ} {T : Set Triple}
  {b s d : ℝ}

/-- `γ` is injective on the left testing arc: the arc lies in
one period. -/
theorem injOn_gamma_left (u : UnitPair A k b s d T) :
    InjOn A.γ (Icc b A.r) := by
  obtain ⟨hdb, hrc, hs⟩ := u.axes
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact A.inj x y h (by linarith [hx.1, hy.2, u.cs, hdb, hrc, hs]) hxy
  · exact A.inj y x h (by linarith [hy.1, hx.2, u.cs, hdb, hrc, hs]) hxy.symm

/-- `γ` is injective on the right testing arc. -/
theorem injOn_gamma_right (u : UnitPair A k b s d T) :
    InjOn A.γ (Icc A.c s) := by
  obtain ⟨hdb, hrc, hs⟩ := u.axes
  intro x hx y hy hxy
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact A.inj x y h (by linarith [hx.1, hy.2, u.br, hdb, hrc, hs]) hxy
  · exact A.inj y x h (by linarith [hy.1, hx.2, u.br, hdb, hrc, hs]) hxy.symm

/-- Cross-arc parameters give distinct curve points. -/
theorem gamma_ne_of_mem_left_right (u : UnitPair A k b s d T)
    {y y' : ℝ} (hy : y ∈ Ioo b A.r) (hy' : y' ∈ Ioo A.c s) :
    A.γ y ≠ A.γ y' := by
  obtain ⟨hdb, hrc, hs⟩ := u.axes
  exact A.inj y y' (by linarith [hy.2, hy'.1, hrc]) (by linarith [hy.1, hy'.2, u.br, hdb, hs])

/-- Unified single-label interval: a barrier carried by one
label parametrization is the image of a compact parameter
interval inside the open testing arc, with curve norm
`≤ 1/√2` throughout. -/
theorem single_label_interval {K : Set ℂ} {f : ℝ → ℂ}
    {lo hi : ℝ} (hf : Continuous f) (hinj : InjOn f (Icc lo hi))
    (hKc : IsCompact K) (hKconn : IsConnected K)
    (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ f '' Icc lo hi)
    (hinter : ∀ y ∈ Icc lo hi, f y ∈ K → y ∈ Ioo lo hi)
    (hnorm : ∀ y : ℝ, ‖f y‖ = Real.sqrt 2 * ‖A.γ y‖) :
    ∃ y1 y2 : ℝ, y1 ∈ Ioo lo hi ∧ y2 ∈ Ioo lo hi ∧ y1 ≤ y2 ∧
      K = f '' Icc y1 y2 ∧
      ∀ y ∈ Icc y1 y2, ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
  have hne : K.Nonempty := by
    obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
      (by fun_prop) (by simp) (by simp)
      (fun u => by
        simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
          Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg u.2.1]
        exact u.2.2)
    exact ⟨_, huK⟩
  obtain ⟨y1, y2, hy1, hy2, hle, hKeq⟩ :=
    eq_image_Icc_of_connected_subset_image hf hinj hKc hKconn hne hsub
  have hy1K : f y1 ∈ K := hKeq ▸ ⟨y1, ⟨le_rfl, hle⟩, rfl⟩
  have hy2K : f y2 ∈ K := hKeq ▸ ⟨y2, ⟨hle, le_rfl⟩, rfl⟩
  refine ⟨y1, y2, hinter y1 hy1 hy1K, hinter y2 hy2 hy2K, hle,
    hKeq, ?_⟩
  intro y hy
  have hfyK : f y ∈ K := hKeq ▸ ⟨y, hy, rfl⟩
  have hle1 : Real.sqrt 2 * ‖A.γ y‖ ≤ 1 := by
    rw [← hnorm y]
    exact (hRet _ hfyK).2.1
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
  linarith [hle1]

theorem injOn_const_mul_gamma {c : ℂ} (hc : c ≠ 0)
    {lo hi : ℝ} (hinj : InjOn A.γ (Icc lo hi)) :
    InjOn (fun y => c * A.γ y) (Icc lo hi) :=
  fun _x hx _y hy h => hinj hx hy (mul_left_cancel₀ hc h)

theorem injOn_swap_comp {f : ℝ → ℂ} {lo hi : ℝ}
    (hinj : InjOn f (Icc lo hi)) :
    InjOn (fun y => swap A.R (f y)) (Icc lo hi) := by
  intro x hx y hy h
  apply hinj hx hy
  have := congrArg (swap A.R) h
  rwa [swap_twice A.unit, swap_twice A.unit] at this

/-- Single label, direct-left: parameter interval in the left
testing arc. -/
theorem single_label_arcA_interval (u : UnitPair A k b s d T)
    {K : Set ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ arcA A b) :
    ∃ y1 y2 : ℝ, y1 ∈ Ioo b A.r ∧ y2 ∈ Ioo b A.r ∧ y1 ≤ y2 ∧
      K = (fun y => P * A.γ y) '' Icc y1 y2 ∧
      ∀ y ∈ Icc y1 y2, ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
  apply single_label_interval (f := fun y => P * A.γ y)
    (continuous_const.mul A.cg)
    (injOn_const_mul_gamma (by simp [P, Complex.ext_iff])
      (injOn_gamma_left u)) hKc hKconn hRet hBlocks hsub
  · intro y hy hfy
    exact mem_Ioo_of_mem_arcA u (hRet _ hfy).2.1 hy rfl
  · intro y
    rw [norm_mul, P_norm]

/-- Single label, direct-right. -/
theorem single_label_arcB_interval (u : UnitPair A k b s d T)
    {K : Set ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ arcB A s) :
    ∃ y1 y2 : ℝ, y1 ∈ Ioo A.c s ∧ y2 ∈ Ioo A.c s ∧ y1 ≤ y2 ∧
      K = (fun y => conj P * A.γ y) '' Icc y1 y2 ∧
      ∀ y ∈ Icc y1 y2, ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
  apply single_label_interval (f := fun y => conj P * A.γ y)
    (continuous_const.mul A.cg)
    (injOn_const_mul_gamma (by simp [P, Complex.ext_iff])
      (injOn_gamma_right u)) hKc hKconn hRet hBlocks hsub
  · intro y hy hfy
    exact mem_Ioo_of_mem_arcB u (hRet _ hfy).2.1 hy rfl
  · intro y
    rw [norm_mul, RCLike.norm_conj, P_norm]

/-- Single label, swap-left. -/
theorem single_label_swapArcA_interval (u : UnitPair A k b s d T)
    {K : Set ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ swap A.R ⁻¹' arcA A b) :
    ∃ y1 y2 : ℝ, y1 ∈ Ioo b A.r ∧ y2 ∈ Ioo b A.r ∧ y1 ≤ y2 ∧
      K = (fun y => swap A.R (P * A.γ y)) '' Icc y1 y2 ∧
      ∀ y ∈ Icc y1 y2, ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
  have hsub' : K ⊆ (fun y => swap A.R (P * A.γ y)) '' Icc b A.r := by
    intro x hxK
    obtain ⟨y, hy, hxy⟩ := hsub hxK
    exact ⟨y, hy, by have h2 := congrArg (swap A.R) hxy; simpa [swap_twice A.unit] using h2⟩
  apply single_label_interval
    (f := fun y => swap A.R (P * A.γ y))
    ((swap_cont A.R).comp (continuous_const.mul A.cg))
    (injOn_swap_comp (injOn_const_mul_gamma
      (by simp [P, Complex.ext_iff]) (injOn_gamma_left u)))
    hKc hKconn hRet hBlocks hsub'
  · intro y hy hfy
    apply mem_Ioo_of_mem_arcA u _ hy rfl
    have hnorm : ‖swap A.R (P * A.γ y)‖ ≤ 1 := (hRet _ hfy).2.1
    rwa [swap_norm A.unit] at hnorm
  · intro y
    rw [swap_norm A.unit, norm_mul, P_norm]

/-- Single label, swap-right. -/
theorem single_label_swapArcB_interval (u : UnitPair A k b s d T)
    {K : Set ℂ} (hKc : IsCompact K) (hKconn : IsConnected K)
    (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ swap A.R ⁻¹' arcB A s) :
    ∃ y1 y2 : ℝ, y1 ∈ Ioo A.c s ∧ y2 ∈ Ioo A.c s ∧ y1 ≤ y2 ∧
      K = (fun y => swap A.R (conj P * A.γ y)) '' Icc y1 y2 ∧
      ∀ y ∈ Icc y1 y2, ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
  have hsub' : K ⊆ (fun y => swap A.R (conj P * A.γ y)) ''
      Icc A.c s := by
    intro x hxK
    obtain ⟨y, hy, hxy⟩ := hsub hxK
    exact ⟨y, hy, by have h2 := congrArg (swap A.R) hxy; simpa [swap_twice A.unit] using h2⟩
  apply single_label_interval
    (f := fun y => swap A.R (conj P * A.γ y))
    ((swap_cont A.R).comp (continuous_const.mul A.cg))
    (injOn_swap_comp (injOn_const_mul_gamma
      (by simp [P, Complex.ext_iff]) (injOn_gamma_right u)))
    hKc hKconn hRet hBlocks hsub'
  · intro y hy hfy
    apply mem_Ioo_of_mem_arcB u _ hy rfl
    have hnorm : ‖swap A.R (conj P * A.γ y)‖ ≤ 1 :=
      (hRet _ hfy).2.1
    rwa [swap_norm A.unit] at hnorm
  · intro y
    rw [swap_norm A.unit, norm_mul, RCLike.norm_conj, P_norm]

/-! ### Wing sign: the label indexes, but does not evaluate

`UnitPair.opposite` holds from `UnitPair + NoExtra` alone, in
both dichotomy branches.  A left label attaches the left wing
sign to every contact, a right label the opposite sign; the
value is a two-case datum neither label determines.  `Only`
constrains pivot-`d` parent triples and receives no triple
from the barrier: a pivot-`d` parent with first coordinate in
a testing arc would satisfy `γ t₂ = i * γ y`, exactly what
`NoExtra` forbids (`no_pivot_parent_left`). -/

theorem wing_sign_left (u : UnitPair A k b s d T)
    (n : NoExtra A b s) :
    ((∀ t ∈ Ioo b A.r, k.ρ (Complex.I * A.γ t) < 0) ∧
      ∀ t ∈ Ioo A.c s, 0 < k.ρ (-Complex.I * A.γ t)) ∨
    ((∀ t ∈ Ioo b A.r, 0 < k.ρ (Complex.I * A.γ t)) ∧
      ∀ t ∈ Ioo A.c s, k.ρ (-Complex.I * A.γ t) < 0) :=
  u.opposite n

/-- No pivot-`d` parent triple has first coordinate in the
left testing arc: it would be a quarter-turn pair, forbidden
by `NoExtra`.  Hence `Only` cannot interact with the barrier
through such triples. -/
theorem no_pivot_parent_left (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {y t₂ : ℝ} (hy : y ∈ Ioo b A.r) :
    A.γ t₂ - A.γ d ≠ Complex.I * (A.γ y - A.γ d) := by
  intro h
  apply n.1 y hy
  refine ⟨t₂, ?_⟩
  simpa [u.origin] using h

theorem no_pivot_parent_right (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {y t₂ : ℝ} (hy : y ∈ Ioo A.c s) :
    A.γ t₂ - A.γ d ≠ -Complex.I * (A.γ y - A.γ d) := by
  intro h
  apply n.2 y hy
  refine ⟨t₂, ?_⟩
  simpa [u.origin] using h

/-! ### Bearing surjectivity for a given barrier, and the
constant-norm obstruction

The bearing dichotomy in `DiagonalContact` returns its own
barrier; combining it with a single label needs the given-`K`
form.  The proof is the same ray--arc--segment test path.
With bearing surjectivity in hand, constant barrier norm is
exactly the extra hypothesis that forces a quarter-turn pair:
choose the bearing of the quarter-turn target, represent the
contact in the single label, and equal norms upgrade bearing
equality to equality.  Radius variation is precisely how the
spiral model escapes. -/

theorem bearing_surjective_or_unit_of_blocks {K : Set ℂ}
    (hKc : IsCompact K) (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I) :
    (∃ x ∈ K, ‖x‖ = 1) ∨ ∀ w : Circle, ∃ x ∈ K, bearing x = w := by
  by_cases hunit : ∃ x ∈ K, ‖x‖ = 1
  · exact Or.inl hunit
  right
  push_neg at hunit
  obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
    (fun u => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg u.2.1]
      exact u.2.2)
  obtain ⟨xmax, hxmaxK, hxmax⟩ :=
    hKc.exists_isMaxOn ⟨_, huK⟩ continuous_norm.continuousOn
  set M : ℝ := ‖xmax‖ with hM
  have hMpos : 0 < M := (hRet xmax hxmaxK).1
  have hMlt : M < 1 :=
    lt_of_le_of_ne (hRet xmax hxmaxK).2.1 (hunit xmax hxmaxK)
  set ρ : ℝ := (M + 1) / 2 with hρ
  have hρM : M < ρ := by rw [hρ]; linarith
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hρpos : 0 < ρ := by linarith
  intro w
  by_contra hw
  push_neg at hw
  -- Ray, arc, segment test path at radius `ρ`.
  let p1 : Path 0 ((ρ : ℂ) * (w : ℂ)) :=
    Path.segment 0 ((ρ : ℂ) * (w : ℂ))
  let p2 : Path ((ρ : ℂ) * (w : ℂ)) ((ρ : ℂ) * Complex.I) :=
    ⟨⟨fun t : I => (ρ : ℂ) *
      (Circle.exp ((1 - (t : ℝ)) * Complex.arg (w : ℂ) +
        (t : ℝ) * (Real.pi / 2)) : ℂ), by
      apply continuous_const.mul
      apply continuous_subtype_val.comp
      apply Circle.exp.continuous.comp
      fun_prop⟩, by
      simp only [sub_zero, one_mul, zero_mul, add_zero]
      congr 1
      simp [bearing], by
      simp only [sub_self, zero_mul, one_mul, zero_add]
      congr 1
      simp [Circle.coe_exp, Complex.exp_pi_div_two_mul_I]⟩
  let p3 : Path ((ρ : ℂ) * Complex.I) Complex.I :=
    Path.segment ((ρ : ℂ) * Complex.I) Complex.I
  let g : Path 0 Complex.I := (p1.trans p2).trans p3
  have hnorm_le : ∀ x ∈ K, ‖x‖ ≤ M := fun x hx => hxmax hx
  obtain ⟨t, htK⟩ := hBlocks (fun t => g t) g.continuous
    g.source g.target (fun t => by
      have htmem : g t ∈ range g := ⟨t, rfl⟩
      rw [show g = (p1.trans p2).trans p3 from rfl,
        Path.trans_range, Path.trans_range] at htmem
      simp only [mem_union] at htmem
      rw [Metric.mem_closedBall, dist_zero_right]
      show ‖g t‖ ≤ 1
      rcases htmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩
      · -- segment `0 → ρw`
        rw [← ha]
        simp only [p1, Path.segment_apply,
          AffineMap.lineMap_apply_module, Complex.real_smul, mul_zero,
          zero_add]
        rw [norm_mul, norm_mul]
        have ha : (a : ℝ) ≤ 1 := a.2.2
        have hw1 : ‖(w : ℂ)‖ = 1 := by simp
        rw [hw1, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg a.2.1, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρpos]
        nlinarith [a.2.1]
      · -- arc at radius `ρ`
        rw [← ha]
        show ‖(ρ : ℂ) * (Circle.exp ((1 - (a : ℝ)) *
          Complex.arg (w : ℂ) + (a : ℝ) * (Real.pi / 2)) : ℂ)‖ ≤ 1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hρpos]
        have : ‖(Circle.exp ((1 - (a : ℝ)) * Complex.arg (w : ℂ) +
            (a : ℝ) * (Real.pi / 2)) : ℂ)‖ = 1 :=
          (Circle.exp _).norm_coe
        rw [this, mul_one]
        exact hρ1.le
      · -- segment `ρi → i`
        rw [← ha]
        simp only [p3, Path.segment_apply,
          AffineMap.lineMap_apply_module, Complex.real_smul]
        have hcoeff : ((1 - (a : ℝ) : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I) +
            (a : ℝ) * Complex.I =
            (((1 - (a : ℝ)) * ρ + (a : ℝ) : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hcoeff, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by nlinarith [a.2.1, a.2.2, hρpos.le, hρ1.le] :
            (0 : ℝ) ≤ (1 - (a : ℝ)) * ρ + (a : ℝ))]
        nlinarith [a.2.1, a.2.2, hρpos, hρ1.le])
  have htmem : g t ∈ range g := ⟨t, rfl⟩
  rw [show g = (p1.trans p2).trans p3 from rfl,
        Path.trans_range, Path.trans_range] at htmem
  simp only [mem_union] at htmem
  rcases htmem with (⟨a, ha⟩ | ⟨a, ha⟩) | ⟨a, ha⟩
  · -- Ray point in `K` has bearing `w`, contradiction.
    apply hw _ htK
    have hz0 : g t ≠ 0 := norm_pos_iff.mp (hRet _ htK).1
    have hform : g t = ((a : ℝ) * ρ : ℂ) * (w : ℂ) := by
      rw [← ha]
      simp only [p1, Path.segment_apply,
        AffineMap.lineMap_apply_module, Complex.real_smul, mul_zero,
        zero_add]
      ring
    have haρ : 0 < (a : ℝ) * ρ :=
      lt_of_le_of_ne (mul_nonneg a.2.1 hρpos.le)
        (fun h => hz0 (by
          rw [hform]
          have h0 : ((a : ℝ) : ℂ) * (ρ : ℂ) = 0 := by
            have h1 : (((a : ℝ) * ρ : ℝ) : ℂ) = 0 := by
              exact_mod_cast h.symm
            push_cast at h1
            exact h1
          rw [h0]
          simp))
    apply Subtype.ext
    have hw1 : ‖(w : ℂ)‖ = 1 := by simp
    have hden : ‖((a : ℝ) : ℂ) * (ρ : ℂ) * (w : ℂ)‖ = (a : ℝ) * ρ := by
      rw [norm_mul, norm_mul, hw1, mul_one]
      simp [abs_of_nonneg a.2.1, abs_of_pos hρpos]
    rw [C4Realization.coe_bearing hz0, hform, hden,
      show ((a : ℝ) : ℂ) * (ρ : ℂ) * (w : ℂ) =
        (((a : ℝ) * ρ : ℝ) : ℂ) * (w : ℂ) by push_cast; ring]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast haρ.ne')
  · -- Arc point has norm `ρ > M`, contradiction.
    have hnorm : ‖g t‖ = ρ := by
      rw [← ha]
      show ‖(ρ : ℂ) * (Circle.exp ((1 - (a : ℝ)) *
        Complex.arg (w : ℂ) + (a : ℝ) * (Real.pi / 2)) : ℂ)‖ = ρ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hρpos]
      have : ‖(Circle.exp ((1 - (a : ℝ)) * Complex.arg (w : ℂ) +
          (a : ℝ) * (Real.pi / 2)) : ℂ)‖ = 1 :=
        (Circle.exp _).norm_coe
      rw [this, mul_one]
    have := hnorm_le _ htK
    rw [hnorm] at this
    linarith
  · -- Segment point has norm `≥ ρ > M`, contradiction.
    have hnorm : ρ ≤ ‖g t‖ := by
      rw [← ha]
      simp only [p3, Path.segment_apply,
        AffineMap.lineMap_apply_module, Complex.real_smul]
      have hcoeff : ((1 - (a : ℝ) : ℝ) : ℂ) * ((ρ : ℂ) * Complex.I) +
          (a : ℝ) * Complex.I =
          (((1 - (a : ℝ)) * ρ + (a : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hcoeff, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by nlinarith [a.2.1, a.2.2, hρpos.le, hρ1.le] :
          (0 : ℝ) ≤ (1 - (a : ℝ)) * ρ + (a : ℝ))]
      nlinarith [a.2.1, a.2.2, hρpos, hρ1.le]
    have := hnorm_le _ htK
    linarith

theorem eq_of_bearing_eq_norm_eq {z w : ℂ} (hz : z ≠ 0)
    (hw : w ≠ 0) (h : bearing z = bearing w) (hn : ‖z‖ = ‖w‖) :
    z = w := by
  have h2 := congrArg (fun u : Circle => (u : ℂ)) h
  dsimp only at h2
  rw [C4Realization.coe_bearing hz, C4Realization.coe_bearing hw,
    hn] at h2
  have hnorm : ((‖w‖ : ℝ) : ℂ) ≠ 0 :=
    by exact_mod_cast norm_ne_zero_iff.mpr hw
  exact mul_right_cancel₀ hnorm ((div_eq_div_iff hnorm hnorm).mp h2)

/-- Constant barrier norm is incompatible with a single label
below unit norm: bearing surjectivity supplies a contact at
the quarter-turn bearing, equal norms upgrade it to a
quarter-turn pair, and `NoExtra` forbids that pair.  Radius
variation is exactly the escape route. -/
theorem constant_norm_false_of_label {K : Set ℂ} {f : ℝ → ℂ}
    {lo hi : ℝ} {q : ℂ} (hKc : IsCompact K)
    (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hrep : ∀ x ∈ K, ∃ y ∈ Ioo lo hi, x = f y)
    (hnorm : ∀ y : ℝ, ‖f y‖ = Real.sqrt 2 * ‖A.γ y‖)
    (htarget : ∀ y0 ∈ Ioo lo hi, ∃ z : ℂ,
      ‖z‖ = Real.sqrt 2 * ‖A.γ y0‖ ∧
      ∀ y ∈ Ioo lo hi, f y = z → A.γ y = q * A.γ y0)
    (hq : ∀ y ∈ Ioo lo hi, q * A.γ y ∉ range A.γ)
    (hsubunit : ∀ x ∈ K, ‖x‖ < 1)
    (hconst : ∀ x ∈ K, ∀ y ∈ K, ‖x‖ = ‖y‖) : False := by
  rcases bearing_surjective_or_unit_of_blocks hKc hRet hBlocks with
    ⟨x, hxK, hxnorm⟩ | hsurj
  · exact absurd hxnorm (ne_of_lt (hsubunit x hxK))
  obtain ⟨u, huK⟩ := hBlocks (fun u : I => ((u : ℝ) : ℂ) * Complex.I)
    (by fun_prop) (by simp) (by simp)
    (fun u => by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg u.2.1]
      exact u.2.2)
  obtain ⟨y0, hy0, hx0⟩ := hrep _ huK
  obtain ⟨z, hznorm, hz⟩ := htarget y0 hy0
  have hγ0 : A.γ y0 ≠ 0 := by
    intro h
    have hnorm0 : ‖f y0‖ = 0 := by rw [hnorm, h]; simp
    have hpos := (hRet _ huK).1
    rw [hx0, hnorm0] at hpos
    exact lt_irrefl 0 hpos
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hznorm
    simp only [norm_zero] at hznorm
    have : ‖A.γ y0‖ = 0 := by
      have hsqrt : (0:ℝ) < Real.sqrt 2 :=
        Real.sqrt_pos.mpr (by norm_num)
      nlinarith [norm_nonneg (A.γ y0)]
    exact hγ0 (norm_eq_zero.mp this)
  obtain ⟨x, hxK, hbx⟩ := hsurj (bearing z)
  obtain ⟨y, hy, hxy⟩ := hrep x hxK
  have hnormxz : ‖x‖ = ‖z‖ := by
    rw [hconst x hxK _ huK, hx0, hnorm, hznorm]
  have hxz : x = z :=
    eq_of_bearing_eq_norm_eq (norm_pos_iff.mp (hRet x hxK).1)
      hz0 hbx hnormxz
  exact hq y0 hy0 ⟨y, hz y hy (hxy.symm.trans hxz)⟩

theorem repr_arcA (u : UnitPair A k b s d T) {K : Set ℂ}
    (hRet : ∀ x ∈ K, Return A b s x) (hsub : K ⊆ arcA A b) :
    ∀ x ∈ K, ∃ y ∈ Ioo b A.r, x = P * A.γ y := by
  intro x hxK
  obtain ⟨y, hy, hxy⟩ := hsub hxK
  exact ⟨y, mem_Ioo_of_mem_arcA u (hRet x hxK).2.1 hy hxy.symm,
    hxy.symm⟩

theorem repr_arcB (u : UnitPair A k b s d T) {K : Set ℂ}
    (hRet : ∀ x ∈ K, Return A b s x) (hsub : K ⊆ arcB A s) :
    ∀ x ∈ K, ∃ y ∈ Ioo A.c s, x = conj P * A.γ y := by
  intro x hxK
  obtain ⟨y, hy, hxy⟩ := hsub hxK
  exact ⟨y, mem_Ioo_of_mem_arcB u (hRet x hxK).2.1 hy hxy.symm,
    hxy.symm⟩

theorem repr_swapArcA (u : UnitPair A k b s d T) {K : Set ℂ}
    (hRet : ∀ x ∈ K, Return A b s x)
    (hsub : K ⊆ swap A.R ⁻¹' arcA A b) :
    ∀ x ∈ K, ∃ y ∈ Ioo b A.r, x = swap A.R (P * A.γ y) := by
  intro x hxK
  obtain ⟨y, hy, hxy⟩ := hsub hxK
  have hnorm : ‖swap A.R x‖ ≤ 1 := by
    rw [swap_norm A.unit]; exact (hRet x hxK).2.1
  refine ⟨y, mem_Ioo_of_mem_arcA u hnorm hy hxy.symm, ?_⟩
  have h2 := congrArg (swap A.R) hxy
  simpa [swap_twice A.unit] using h2.symm

theorem repr_swapArcB (u : UnitPair A k b s d T) {K : Set ℂ}
    (hRet : ∀ x ∈ K, Return A b s x)
    (hsub : K ⊆ swap A.R ⁻¹' arcB A s) :
    ∀ x ∈ K, ∃ y ∈ Ioo A.c s,
      x = swap A.R (conj P * A.γ y) := by
  intro x hxK
  obtain ⟨y, hy, hxy⟩ := hsub hxK
  have hnorm : ‖swap A.R x‖ ≤ 1 := by
    rw [swap_norm A.unit]; exact (hRet x hxK).2.1
  refine ⟨y, mem_Ioo_of_mem_arcB u hnorm hy hxy.symm, ?_⟩
  have h2 := congrArg (swap A.R) hxy
  simpa [swap_twice A.unit] using h2.symm

/-- Constant-norm obstruction, direct-left label. -/
theorem single_label_arcA_constant_norm_false
    (u : UnitPair A k b s d T) (n : NoExtra A b s) {K : Set ℂ}
    (hKc : IsCompact K) (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ arcA A b) (hsubunit : ∀ x ∈ K, ‖x‖ < 1)
    (hconst : ∀ x ∈ K, ∀ y ∈ K, ‖x‖ = ‖y‖) : False := by
  apply constant_norm_false_of_label (f := fun y => P * A.γ y)
    (q := Complex.I) hKc hRet hBlocks (repr_arcA u hRet hsub)
    _ _ _ hsubunit hconst
  · intro y; rw [norm_mul, P_norm]
  · intro y0 _
    refine ⟨P * (Complex.I * A.γ y0), ?_, ?_⟩
    · rw [norm_mul, norm_mul, P_norm, Complex.norm_I, one_mul]
    · intro y _ h
      exact mul_left_cancel₀ (by simp [P, Complex.ext_iff]) h
  · intro y hy
    exact n.1 y hy

/-- Constant-norm obstruction, direct-right label. -/
theorem single_label_arcB_constant_norm_false
    (u : UnitPair A k b s d T) (n : NoExtra A b s) {K : Set ℂ}
    (hKc : IsCompact K) (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ arcB A s) (hsubunit : ∀ x ∈ K, ‖x‖ < 1)
    (hconst : ∀ x ∈ K, ∀ y ∈ K, ‖x‖ = ‖y‖) : False := by
  apply constant_norm_false_of_label (f := fun y => conj P * A.γ y)
    (q := -Complex.I) hKc hRet hBlocks (repr_arcB u hRet hsub)
    _ _ _ hsubunit hconst
  · intro y; rw [norm_mul, RCLike.norm_conj, P_norm]
  · intro y0 _
    refine ⟨conj P * (-Complex.I * A.γ y0), ?_, ?_⟩
    · simp [norm_mul, RCLike.norm_conj, P_norm]
    · intro y _ h
      exact mul_left_cancel₀ (by simp [P, Complex.ext_iff]) h
  · intro y hy
    exact n.2 y hy

/-- Constant-norm obstruction, swap-left label. -/
theorem single_label_swapArcA_constant_norm_false
    (u : UnitPair A k b s d T) (n : NoExtra A b s) {K : Set ℂ}
    (hKc : IsCompact K) (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ swap A.R ⁻¹' arcA A b)
    (hsubunit : ∀ x ∈ K, ‖x‖ < 1)
    (hconst : ∀ x ∈ K, ∀ y ∈ K, ‖x‖ = ‖y‖) : False := by
  apply constant_norm_false_of_label
    (f := fun y => swap A.R (P * A.γ y)) (q := Complex.I)
    hKc hRet hBlocks (repr_swapArcA u hRet hsub)
    _ _ _ hsubunit hconst
  · intro y; rw [swap_norm A.unit, norm_mul, P_norm]
  · intro y0 _
    refine ⟨swap A.R (P * (Complex.I * A.γ y0)), ?_, ?_⟩
    · rw [swap_norm A.unit, norm_mul, norm_mul, P_norm,
        Complex.norm_I, one_mul]
    · intro y _ h
      have h2 := congrArg (swap A.R) h
      rw [swap_twice A.unit, swap_twice A.unit] at h2
      exact mul_left_cancel₀ (by simp [P, Complex.ext_iff]) h2
  · intro y hy
    exact n.1 y hy

/-- Constant-norm obstruction, swap-right label. -/
theorem single_label_swapArcB_constant_norm_false
    (u : UnitPair A k b s d T) (n : NoExtra A b s) {K : Set ℂ}
    (hKc : IsCompact K) (hRet : ∀ x ∈ K, Return A b s x)
    (hBlocks : Blocks K (Metric.closedBall 0 1) 0 Complex.I)
    (hsub : K ⊆ swap A.R ⁻¹' arcB A s)
    (hsubunit : ∀ x ∈ K, ‖x‖ < 1)
    (hconst : ∀ x ∈ K, ∀ y ∈ K, ‖x‖ = ‖y‖) : False := by
  apply constant_norm_false_of_label
    (f := fun y => swap A.R (conj P * A.γ y)) (q := -Complex.I)
    hKc hRet hBlocks (repr_swapArcB u hRet hsub)
    _ _ _ hsubunit hconst
  · intro y
    rw [swap_norm A.unit, norm_mul, RCLike.norm_conj, P_norm]
  · intro y0 _
    refine ⟨swap A.R (conj P * (-Complex.I * A.γ y0)), ?_, ?_⟩
    · simp [swap_norm A.unit, norm_mul, RCLike.norm_conj, P_norm]
    · intro y _ h
      have h2 := congrArg (swap A.R) h
      rw [swap_twice A.unit, swap_twice A.unit] at h2
      exact mul_left_cancel₀ (by simp [P, Complex.ext_iff]) h2
  · intro y hy
    exact n.2 y hy

theorem swap_P (R : ℂ) : swap R P = P * R := by
  have h := swap_P_mul R 1
  simpa using h

theorem swap_PR {R : ℂ} (hR : ‖R‖ = 1) : swap R (P * R) = P := by
  rw [swap_P_mul, mul_assoc, mul_conj_self hR, mul_one]

/-! ### Prediction contacts: the extra input that pays off

The prediction height `ρ (P * γ y)` is positive at both left
arc endpoints (`UnitPair.interior`).  If it dips negative
inside the arc, IVT forces prediction contacts
`P * γ y ∈ range γ` on both sides: three corners
`0, γ y, P * γ y` of a square whose fourth corner `i * γ y`
is exactly what `NoExtra` excludes.  No sign control on
`ρ (P * γ y)` is currently available; that is the precise
missing input for the direct labels, and analogously for the
other three label maps. -/

theorem prediction_contacts_of_neg {f : ℝ → ℂ} {lo hi y0 : ℝ}
    (hf : Continuous f) (hlo : 0 < k.ρ (f lo))
    (hhi : 0 < k.ρ (f hi)) (hy0 : y0 ∈ Ioo lo hi)
    (hneg : k.ρ (f y0) < 0) :
    (∃ y ∈ Ioo lo y0, f y ∈ range A.γ) ∧
    ∃ y ∈ Ioo y0 hi, f y ∈ range A.γ := by
  set g : ℝ → ℝ := fun y => k.ρ (f y) with hg
  have hgc : Continuous g := k.cr.comp hf
  constructor
  · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc' hy0.1.le
      hgc.continuousOn (show (0:ℝ) ∈ Icc (g y0) (g lo) from
        ⟨hneg.le, hlo.le⟩)
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => by
      rw [← h] at hgy; exact absurd hgy (ne_of_gt hlo)),
      lt_of_le_of_ne hy.2 (fun h => by
        rw [h] at hgy; exact absurd hgy (ne_of_lt hneg))⟩, ?_⟩
    exact (k.boundary _).mp hgy
  · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hy0.2.le
      hgc.continuousOn (show (0:ℝ) ∈ Icc (g y0) (g hi) from
        ⟨hneg.le, hhi.le⟩)
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => by
      rw [← h] at hgy; exact absurd hgy (ne_of_lt hneg)),
      lt_of_le_of_ne hy.2 (fun h => by
        rw [h] at hgy; exact absurd hgy (ne_of_gt hhi))⟩, ?_⟩
    exact (k.boundary _).mp hgy

/-- Prediction contacts on the left arc from a negative
prediction height. -/
theorem prediction_contact_left (u : UnitPair A k b s d T)
    {y0 : ℝ} (hy0 : y0 ∈ Ioo b A.r)
    (hneg : k.ρ (P * A.γ y0) < 0) :
    (∃ y ∈ Ioo b y0, P * A.γ y ∈ range A.γ) ∧
    ∃ y ∈ Ioo y0 A.r, P * A.γ y ∈ range A.γ := by
  apply prediction_contacts_of_neg (continuous_const.mul A.cg)
    _ _ hy0 hneg
  · rw [u.one, mul_one]; exact u.interior.1
  · rw [A.data.atR]; exact u.interior.2

/-- Prediction contacts on the right arc. -/
theorem prediction_contact_right (u : UnitPair A k b s d T)
    {y0 : ℝ} (hy0 : y0 ∈ Ioo A.c s)
    (hneg : k.ρ (conj P * A.γ y0) < 0) :
    (∃ y ∈ Ioo A.c y0, conj P * A.γ y ∈ range A.γ) ∧
    ∃ y ∈ Ioo y0 s, conj P * A.γ y ∈ range A.γ := by
  have hP : conj P * Complex.I = P := by
    apply Complex.ext <;> simp [P]
  have hPR : conj P * (Complex.I * A.R) = P * A.R := by
    apply Complex.ext <;> simp [P] <;> ring
  apply prediction_contacts_of_neg (continuous_const.mul A.cg)
    _ _ hy0 hneg
  · rw [A.data.atC, hP]; exact u.interior.1
  · rw [u.last_mark, hPR]; exact u.interior.2

/-- Prediction contacts for the swap-left label map. -/
theorem prediction_contact_swap_left (u : UnitPair A k b s d T)
    {y0 : ℝ} (hy0 : y0 ∈ Ioo b A.r)
    (hneg : k.ρ (swap A.R (P * A.γ y0)) < 0) :
    (∃ y ∈ Ioo b y0, swap A.R (P * A.γ y) ∈ range A.γ) ∧
    ∃ y ∈ Ioo y0 A.r, swap A.R (P * A.γ y) ∈ range A.γ := by
  apply prediction_contacts_of_neg
    ((swap_cont A.R).comp (continuous_const.mul A.cg)) _ _ hy0 hneg
  · simp only [Function.comp_apply]
    rw [u.one, mul_one, swap_P]
    exact u.interior.2
  · simp only [Function.comp_apply]
    rw [A.data.atR, swap_PR A.unit]
    exact u.interior.1

/-- Prediction contacts for the swap-right label map. -/
theorem prediction_contact_swap_right (u : UnitPair A k b s d T)
    {y0 : ℝ} (hy0 : y0 ∈ Ioo A.c s)
    (hneg : k.ρ (swap A.R (conj P * A.γ y0)) < 0) :
    (∃ y ∈ Ioo A.c y0, swap A.R (conj P * A.γ y) ∈ range A.γ) ∧
    ∃ y ∈ Ioo y0 s, swap A.R (conj P * A.γ y) ∈ range A.γ := by
  have hP : conj P * Complex.I = P := by
    apply Complex.ext <;> simp [P]
  have hPR : conj P * (Complex.I * A.R) = P * A.R := by
    apply Complex.ext <;> simp [P] <;> ring
  apply prediction_contacts_of_neg
    ((swap_cont A.R).comp (continuous_const.mul A.cg)) _ _ hy0 hneg
  · simp only [Function.comp_apply]
    rw [A.data.atC, hP, swap_P]
    exact u.interior.2
  · simp only [Function.comp_apply]
    rw [u.last_mark, hPR, swap_PR A.unit]
    exact u.interior.1

/-! ### Strengthened dichotomy: interface point and norm bound

As stated, the reflection existentials in
`separates_label_dichotomy` forget the interface point and
its norm bound.  That matters: a same-arc reflection pair
with no norm bound is not the content of the interface
branch.  The interface point `x ∈ K` has `‖x‖ ≤ 1`, so the
reflection pair it unwinds to consists of small curve points
`‖γ y‖, ‖γ y'‖ ≤ 1/√2`.  The strengthened form below also
records that the single-label branch arises exactly when
there is no direct--swap interface. -/

/-- Unwinding an actual direct--swap interface point, with
the norm bound the dichotomy statement drops. -/
theorem reflection_of_interface (u : UnitPair A k b s d T)
    (_n : NoExtra A b s) {x : ℂ} (hxnorm : ‖x‖ ≤ 1)
    (hxD : x ∈ arcA A b ∪ arcB A s)
    (hxS : x ∈ swap A.R ⁻¹' arcA A b ∪ swap A.R ⁻¹' arcB A s) :
    (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo b A.r,
      A.γ y' = A.R * conj (A.γ y) ∧ ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
    (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo A.c s,
      A.γ y' = -A.R * conj (A.γ y) ∧ ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
    (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo A.c s,
      A.γ y' = Complex.I * A.R * conj (A.γ y) ∧
      ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
    (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo b A.r,
      A.γ y' = Complex.I * A.R * conj (A.γ y) ∧
      ‖A.γ y‖ ≤ 1 / Real.sqrt 2) := by
  have hswapnorm : ‖swap A.R x‖ ≤ 1 := by
    rw [swap_norm A.unit]; exact hxnorm
  have hnorm_of_P : ∀ y : ℝ, x = P * A.γ y →
      ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
    intro y hxy
    have hle : Real.sqrt 2 * ‖A.γ y‖ ≤ 1 := by
      have h1 : ‖P * A.γ y‖ ≤ 1 := by rw [← hxy]; exact hxnorm
      rwa [norm_mul, P_norm] at h1
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
    linarith
  have hnorm_of_conjP : ∀ y : ℝ, x = conj P * A.γ y →
      ‖A.γ y‖ ≤ 1 / Real.sqrt 2 := by
    intro y hxy
    have hle : Real.sqrt 2 * ‖A.γ y‖ ≤ 1 := by
      have h1 : ‖conj P * A.γ y‖ ≤ 1 := by rw [← hxy]; exact hxnorm
      rwa [norm_mul, RCLike.norm_conj, P_norm] at h1
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2))]
    linarith
  rcases hxD with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩ <;>
    rcases hxS with ⟨y', hy', hxy'⟩ | ⟨y', hy', hxy'⟩
  all_goals dsimp only at hxy hxy'
  · -- A ∩ C
    have hyo := mem_Ioo_of_mem_arcA u hxnorm hy hxy.symm
    have hy'o := mem_Ioo_of_mem_arcA u hswapnorm hy' hxy'.symm
    refine Or.inl ⟨y, hyo, y', hy'o, ?_,
      hnorm_of_P y hxy.symm⟩
    have h1 : P * A.γ y' = P * A.R * conj (A.γ y) := by
      rw [hxy', ← hxy, swap_P_mul]
    exact mul_left_cancel₀ (by simp [P, Complex.ext_iff] : P ≠ 0)
      (by linear_combination h1)
  · -- A ∩ D
    have hyo := mem_Ioo_of_mem_arcA u hxnorm hy hxy.symm
    have hy'o := mem_Ioo_of_mem_arcB u hswapnorm hy' hxy'.symm
    refine Or.inr (Or.inr (Or.inl ⟨y, hyo, y', hy'o, ?_,
      hnorm_of_P y hxy.symm⟩))
    have h1 : conj P * A.γ y' = P * A.R * conj (A.γ y) := by
      rw [hxy', ← hxy, swap_P_mul]
    simp only [Encounter.P, map_add, map_one, Complex.conj_I] at h1
    linear_combination ((1 + Complex.I) / 2) * h1 +
      ((A.γ y' + A.R * conj (A.γ y)) / 2) * Complex.I_mul_I
  · -- B ∩ C
    have hyo := mem_Ioo_of_mem_arcB u hxnorm hy hxy.symm
    have hy'o := mem_Ioo_of_mem_arcA u hswapnorm hy' hxy'.symm
    refine Or.inr (Or.inr (Or.inr ⟨y, hyo, y', hy'o, ?_,
      hnorm_of_conjP y hxy.symm⟩))
    have h1 : P * A.γ y' = Complex.I * P * A.R * conj (A.γ y) := by
      rw [hxy', ← hxy, swap_conjP_mul]
    exact mul_left_cancel₀ (by simp [P, Complex.ext_iff] : P ≠ 0)
      (by linear_combination h1)
  · -- B ∩ D
    have hyo := mem_Ioo_of_mem_arcB u hxnorm hy hxy.symm
    have hy'o := mem_Ioo_of_mem_arcB u hswapnorm hy' hxy'.symm
    refine Or.inr (Or.inl ⟨y, hyo, y', hy'o, ?_,
      hnorm_of_conjP y hxy.symm⟩)
    have h1 : conj P * A.γ y' =
        Complex.I * P * A.R * conj (A.γ y) := by
      rw [hxy', ← hxy, swap_conjP_mul]
    simp only [Encounter.P, map_add, map_one, Complex.conj_I] at h1
    linear_combination ((1 + Complex.I) / 2) * h1 +
      (A.γ y' / 2 + A.R * conj (A.γ y) +
        Complex.I * A.R * conj (A.γ y) / 2) * Complex.I_mul_I

/-- Strengthened selector-state dichotomy: either a single
label with no direct--swap interface, or an actual interface
point unwinding to a small reflection pair. -/
theorem separates_label_dichotomy' (u : UnitPair A k b s d T)
    (h : Separates A b s) (n : NoExtra A b s) :
    ∃ K : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      (∀ x ∈ K, Return A b s x) ∧
      K = (K ∩ arcA A b) ∪ (K ∩ arcB A s) ∪
        (K ∩ swap A.R ⁻¹' arcA A b) ∪
        (K ∩ swap A.R ⁻¹' arcB A s) ∧
      Disjoint (K ∩ arcA A b) (K ∩ arcB A s) ∧
      Disjoint (K ∩ swap A.R ⁻¹' arcA A b)
        (K ∩ swap A.R ⁻¹' arcB A s) ∧
      (((K = K ∩ arcA A b) ∨ (K = K ∩ arcB A s) ∨
        (K = K ∩ swap A.R ⁻¹' arcA A b) ∨
        (K = K ∩ swap A.R ⁻¹' arcB A s)) ∧
        Disjoint (K ∩ (arcA A b ∪ arcB A s))
          (K ∩ (swap A.R ⁻¹' arcA A b ∪
            swap A.R ⁻¹' arcB A s)) ∨
      ∃ x ∈ K, x ∈ arcA A b ∪ arcB A s ∧
        x ∈ swap A.R ⁻¹' arcA A b ∪ swap A.R ⁻¹' arcB A s ∧
        ((∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo b A.r,
          A.γ y' = A.R * conj (A.γ y) ∧
          ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
        (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo A.c s,
          A.γ y' = -A.R * conj (A.γ y) ∧
          ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
        (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo A.c s,
          A.γ y' = Complex.I * A.R * conj (A.γ y) ∧
          ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
        (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo b A.r,
          A.γ y' = Complex.I * A.R * conj (A.γ y) ∧
          ‖A.γ y‖ ≤ 1 / Real.sqrt 2))) := by
  obtain ⟨K, hKc, hKconn, hBlocks, hRet, -, -, -, -, hKeq,
    hdisjAB, hdisjCD, -⟩ := separates_label_dichotomy u h n
  refine ⟨K, hKc, hKconn, hBlocks, hRet, hKeq, hdisjAB,
    hdisjCD, ?_⟩
  set D : Set ℂ := arcA A b ∪ arcB A s with hD
  set S : Set ℂ := swap A.R ⁻¹' arcA A b ∪
    swap A.R ⁻¹' arcB A s with hS
  by_cases hinter : ∃ x ∈ K, x ∈ D ∧ x ∈ S
  · obtain ⟨x, hxK, hxD, hxS⟩ := hinter
    exact Or.inr ⟨x, hxK, hxD, hxS,
      reflection_of_interface u n (hRet x hxK).2.1 hxD hxS⟩
  · push_neg at hinter
    have hdisjDS : Disjoint (K ∩ D) (K ∩ S) := by
      apply Set.disjoint_left.mpr
      rintro x ⟨hxK, hxD⟩ ⟨-, hxS⟩
      exact hinter x hxK hxD hxS
    have hcoverDS : K ⊆ D ∪ S := by
      intro x hxK
      have hx := hKeq ▸ hxK
      rcases hx with ((⟨-, h1⟩ | ⟨-, h1⟩) | ⟨-, h1⟩) | ⟨-, h1⟩
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hDclosed : IsClosed D :=
      ((isCompact_arcA A b).union (isCompact_arcB A s)).isClosed
    have hSclosed : IsClosed S :=
      ((isCompact_swap_preimage_arcA A b).union
        (isCompact_swap_preimage_arcB A s)).isClosed
    have hsingle : (K = K ∩ arcA A b) ∨ (K = K ∩ arcB A s) ∨
        (K = K ∩ swap A.R ⁻¹' arcA A b) ∨
        (K = K ∩ swap A.R ⁻¹' arcB A s) := by
      rcases subset_of_connected_cover_disjoint hKconn hcoverDS
          hDclosed hSclosed hdisjDS with hKD | hKS
      · rcases subset_of_connected_cover_disjoint hKconn
            (fun x hxK => hKD hxK)
            (isCompact_arcA A b).isClosed
            (isCompact_arcB A s).isClosed
            hdisjAB
            with h1 | h1
        · exact Or.inl (subset_antisymm (fun x hx => ⟨hx, h1 hx⟩) inter_subset_left)
        · exact Or.inr (Or.inl (subset_antisymm
            (fun x hx => ⟨hx, h1 hx⟩) inter_subset_left))
      · rcases subset_of_connected_cover_disjoint hKconn
            (fun x hxK => hKS hxK)
            (isCompact_swap_preimage_arcA A b).isClosed
            (isCompact_swap_preimage_arcB A s).isClosed
            hdisjCD
            with h1 | h1
        · exact Or.inr (Or.inr (Or.inl (subset_antisymm
            (fun x hx => ⟨hx, h1 hx⟩) inter_subset_left)))
        · exact Or.inr (Or.inr (Or.inr (subset_antisymm
            (fun x hx => ⟨hx, h1 hx⟩) inter_subset_left)))
    exact Or.inl ⟨hsingle, hdisjDS⟩

/-! ### Same-arc reflection existentials are vacuous

An arc joining a point to its reflection crosses the
reflection axis.  Hence the same-arc reflection disjuncts of
the original dichotomy statement hold for every `UnitPair`,
with no barrier and no interface: they carry no content.
The content of the interface branch is the interface point
and its norm bound, recorded in
`separates_label_dichotomy'`. -/

/-- An arc from `a` to its reflection crosses the axis. -/
theorem axis_exists_of_reflect_endpoints {c : ℂ} (hc : ‖c‖ = 1)
    {f : ℝ → ℂ} (hf : Continuous f) {lo hi : ℝ} (hlohi : lo < hi)
    {a : ℂ} (hlo : f lo = a) (hhi : f hi = reflect c a)
    (ha : reflect c a ≠ a) :
    ∃ y ∈ Ioo lo hi, reflect c (f y) = f y := by
  by_cases hc1 : c = 1
  · -- Reflection is conjugation; imaginary part changes sign.
    have hima : a.im ≠ 0 := by
      intro h
      apply ha
      rw [hc1]
      simp only [reflect, one_mul]
      apply Complex.ext <;> simp [h]
    have hcont : Continuous fun y => (f y).im :=
      Complex.continuous_im.comp hf
    have hlo' : (f lo).im = a.im := by rw [hlo]
    have hhi' : (f hi).im = -a.im := by
      rw [hhi, hc1]
      simp [reflect]
    have hmem : (0:ℝ) ∈ Icc ((f lo).im) ((f hi).im) ∨
        (0:ℝ) ∈ Icc ((f hi).im) ((f lo).im) := by
      rw [hlo', hhi']
      rcases lt_or_gt_of_ne hima with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hgy⟩ := hmem.elim
      (fun h => intermediate_value_Icc hlohi.le
        hcont.continuousOn h)
      (fun h => intermediate_value_Icc' hlohi.le
        hcont.continuousOn h)
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => by
      rw [← h] at hgy; exact hima (hlo' ▸ hgy)),
      lt_of_le_of_ne hy.2 (fun h => by
        rw [h] at hgy; exact hima (by linarith [hgy, hhi']))⟩,
      ?_⟩
    rw [hc1]
    simp only [reflect, one_mul]
    apply Complex.ext <;> simp [hgy]
  · -- Anti-fixed coordinate along `1 - c`.
    set v : ℂ := 1 - c with hv
    have hv0 : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
    have hanti : ∀ z : ℂ, reflect c (z - reflect c z) =
        -(z - reflect c z) := fun z => (reflect_midpoint hc z).2
    have hvanti : reflect c v = -v := by
      simp only [hv, reflect, map_sub, map_one]
      rw [mul_sub, mul_one, mul_conj_self hc]
      ring
    -- Real coordinate of `z - reflect c z` along `v`.
    set t : ℂ → ℝ := fun z => ((z - reflect c z) / v).re with ht
    have ht_eq : ∀ z : ℂ, z - reflect c z = t z * v := by
      intro z
      obtain ⟨r, hr⟩ := exists_real_mul_of_reflect_neg hc
        (hanti z) hvanti hv0
      have : t z = r := by
        simp only [ht, hr]
        rw [mul_div_cancel_right₀ _ hv0]
        simp
      rw [this, hr]
    have htcont : Continuous fun y => t (f y) :=
      Complex.continuous_re.comp
        ((hf.sub (continuous_const.mul
          (Complex.continuous_conj.comp hf))).div_const v)
    have hta : t a ≠ 0 := by
      intro h
      apply ha
      have := ht_eq a
      rw [h] at this
      simp only [Complex.ofReal_zero, zero_mul] at this
      exact (sub_eq_zero.mp this).symm
    have hthi : t (f hi) = -t a := by
      rw [hhi]
      have h1 : reflect c a - reflect c (reflect c a) =
          -(a - reflect c a) := by
        rw [reflect_reflect hc]; ring
      simp only [ht, h1, neg_div, Complex.neg_re]
    have htlo : t (f lo) = t a := by rw [hlo]
    have hmem : (0:ℝ) ∈ Icc (t (f lo)) (t (f hi)) ∨
        (0:ℝ) ∈ Icc (t (f hi)) (t (f lo)) := by
      rw [htlo, hthi]
      rcases lt_or_gt_of_ne hta with h | h
      · exact Or.inl ⟨by linarith, by linarith⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    obtain ⟨y, hy, hgy⟩ := hmem.elim
      (fun h => intermediate_value_Icc hlohi.le
        htcont.continuousOn h)
      (fun h => intermediate_value_Icc' hlohi.le
        htcont.continuousOn h)
    dsimp only at hgy
    refine ⟨y, ⟨lt_of_le_of_ne hy.1 (fun h => by
      rw [← h] at hgy; exact hta (htlo ▸ hgy)),
      lt_of_le_of_ne hy.2 (fun h => by
        rw [h] at hgy; exact hta (by linarith [hgy, hthi]))⟩,
      ?_⟩
    have h0 : f y - reflect c (f y) = 0 := by
      rw [ht_eq (f y), hgy]
      simp
    exact (sub_eq_zero.mp h0).symm

/-- Left-arc axis point: the left--left reflection existential
holds with `y' = y`, no barrier needed. -/
theorem reflection_left_axis_exists (u : UnitPair A k b s d T) :
    ∃ y ∈ Ioo b A.r, A.γ y = A.R * conj (A.γ y) := by
  obtain ⟨y, hy, h⟩ := axis_exists_of_reflect_endpoints A.unit
    A.cg u.br (a := 1) u.one (by rw [A.data.atR]; simp [reflect])
    (by simp [reflect, A.ne])
  exact ⟨y, hy, h.symm⟩

/-- Right-arc axis point. -/
theorem reflection_right_axis_exists (u : UnitPair A k b s d T) :
    ∃ y ∈ Ioo A.c s, A.γ y = -A.R * conj (A.γ y) := by
  have hc : ‖-A.R‖ = 1 := by simp [A.unit]
  obtain ⟨y, hy, h⟩ := axis_exists_of_reflect_endpoints hc
    A.cg u.cs (a := Complex.I) A.data.atC (by
      rw [u.last_mark]
      simp only [reflect, map_mul, Complex.conj_I]
      ring)
    (by
      simp only [reflect, map_mul, Complex.conj_I]
      intro h
      have : A.R = 1 := by
        have h2 := congrArg (fun z => z / Complex.I) h
        simp at h2
        linear_combination h2
      exact A.ne this)
  exact ⟨y, hy, h.symm⟩

/-! ### Reflection pair geometry and exclusions -/

/-- Left--left reflection pair: isosceles trapezoid on the
endpoint pair `1, R`, equal norms, distinct or axis-fixed,
and never a quarter-turn pair. -/
theorem reflection_left_trapezoid (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {y y' : ℝ} (hy : y ∈ Ioo b A.r)
    (hy' : y' ∈ Ioo b A.r)
    (h : A.γ y' = A.R * conj (A.γ y)) :
    dist (A.γ y) 1 = dist (A.γ y') A.R ∧
    dist (A.γ y) A.R = dist (A.γ y') 1 ∧
    (∃ t : ℝ, A.γ y' - A.γ y = t * (A.R - 1)) ∧
    ‖A.γ y'‖ = ‖A.γ y‖ ∧ (y = y' ∨ A.γ y ≠ A.γ y') ∧
    A.γ y' ≠ Complex.I * A.γ y := by
  have hreflect : reflect A.R (A.γ y) = A.γ y' := h.symm
  have h1 : reflect A.R 1 = A.R := by simp [reflect]
  have htrap := reflect_trapezoid A.unit (a := (1:ℂ)) (z := A.γ y)
    (by rw [h1]; exact A.ne)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := htrap.1
    rw [hreflect, h1] at h2; exact h2
  · have h2 := htrap.2.1
    rw [h1, hreflect] at h2; exact h2
  · obtain ⟨t, ht⟩ := htrap.2.2
    rw [hreflect, h1] at ht
    exact ⟨t, ht⟩
  · rw [← hreflect, norm_reflect A.unit]
  · by_cases hyy : y = y'
    · exact Or.inl hyy
    · exact Or.inr (fun hγ => hyy
        (injOn_gamma_left u ⟨hy.1.le, hy.2.le⟩
          ⟨hy'.1.le, hy'.2.le⟩ hγ))
  · intro hγ
    exact n.1 y hy ⟨y', hγ⟩

/-- Right--right reflection pair: trapezoid on `i, iR`. -/
theorem reflection_right_trapezoid (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {y y' : ℝ} (hy : y ∈ Ioo A.c s)
    (hy' : y' ∈ Ioo A.c s)
    (h : A.γ y' = -A.R * conj (A.γ y)) :
    dist (A.γ y) Complex.I = dist (A.γ y') (Complex.I * A.R) ∧
    dist (A.γ y) (Complex.I * A.R) = dist (A.γ y') Complex.I ∧
    (∃ t : ℝ, A.γ y' - A.γ y = t * (Complex.I * A.R - Complex.I)) ∧
    ‖A.γ y'‖ = ‖A.γ y‖ ∧ (y = y' ∨ A.γ y ≠ A.γ y') ∧
    A.γ y' ≠ -Complex.I * A.γ y := by
  have hc : ‖-A.R‖ = 1 := by simp [A.unit]
  have hreflect : reflect (-A.R) (A.γ y) = A.γ y' := h.symm
  have hi : reflect (-A.R) Complex.I = Complex.I * A.R := by
    show (-A.R) * conj Complex.I = Complex.I * A.R
    rw [Complex.conj_I]
    ring
  have htrap := reflect_trapezoid hc (a := Complex.I) (z := A.γ y)
    (by
      rw [hi]
      intro hcon
      apply A.ne
      have h2 := congrArg (fun z => z / Complex.I) hcon
      simp at h2
      exact h2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := htrap.1
    rw [hreflect, hi] at h2; exact h2
  · have h2 := htrap.2.1
    rw [hi, hreflect] at h2; exact h2
  · obtain ⟨t, ht⟩ := htrap.2.2
    rw [hreflect, hi] at ht
    exact ⟨t, ht⟩
  · rw [← hreflect, norm_reflect hc]
  · by_cases hyy : y = y'
    · exact Or.inl hyy
    · exact Or.inr (fun hγ => hyy
        (injOn_gamma_right u ⟨hy.1.le, hy.2.le⟩
          ⟨hy'.1.le, hy'.2.le⟩ hγ))
  · intro hγ
    exact n.2 y hy ⟨y', hγ⟩

/-- Cross-arc reflection pair (left to right): automatically
distinct points, equal norms, and the conjugate point is
excluded from the curve by `NoExtra` on the right arc. -/
theorem reflection_cross_left_right (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {y y' : ℝ} (hy : y ∈ Ioo b A.r)
    (hy' : y' ∈ Ioo A.c s)
    (h : A.γ y' = Complex.I * A.R * conj (A.γ y)) :
    A.γ y ≠ A.γ y' ∧ ‖A.γ y'‖ = ‖A.γ y‖ ∧
    A.γ y' ≠ Complex.I * A.γ y ∧
    A.R * conj (A.γ y) ∉ range A.γ := by
  have hc : ‖Complex.I * A.R‖ = 1 := by simp [A.unit]
  refine ⟨gamma_ne_of_mem_left_right u hy hy', ?_, ?_, ?_⟩
  · rw [h, norm_mul, norm_mul, Complex.norm_I, A.unit]
    simp
  · intro hγ
    exact n.1 y hy ⟨y', hγ⟩
  · have h2 : -Complex.I * A.γ y' = A.R * conj (A.γ y) := by
      rw [h]
      linear_combination
        (-(A.R * conj (A.γ y))) * Complex.I_mul_I
    rw [← h2]
    exact n.2 y' hy'

/-- Cross-arc reflection pair (right to left). -/
theorem reflection_cross_right_left (u : UnitPair A k b s d T)
    (n : NoExtra A b s) {y y' : ℝ} (hy : y ∈ Ioo A.c s)
    (hy' : y' ∈ Ioo b A.r)
    (h : A.γ y' = Complex.I * A.R * conj (A.γ y)) :
    A.γ y ≠ A.γ y' ∧ ‖A.γ y'‖ = ‖A.γ y‖ ∧
    A.γ y' ≠ -Complex.I * A.γ y ∧
    -A.R * conj (A.γ y) ∉ range A.γ := by
  refine ⟨fun hγ => gamma_ne_of_mem_left_right u hy' hy hγ.symm,
    ?_, ?_, ?_⟩
  · rw [h, norm_mul, norm_mul, Complex.norm_I, A.unit]
    simp
  · intro hγ
    exact n.2 y hy ⟨y', hγ⟩
  · have h2 : Complex.I * A.γ y' = -A.R * conj (A.γ y) := by
      rw [h]
      linear_combination
        (A.R * conj (A.γ y)) * Complex.I_mul_I
    rw [← h2]
    exact n.1 y' hy'

/-! ### Swap invariance would give reflection everywhere

The ambient barrier set is swap-invariant, but the connected
barrier `K` is not known to be.  If it were, every point of a
single-label barrier would be an interface point.  This is
the exact extra hypothesis that turns the single-label
branch into a reflection continuum. -/

theorem reflection_of_swap_invariant_single_label
    (u : UnitPair A k b s d T) (n : NoExtra A b s) {K : Set ℂ}
    (hRet : ∀ x ∈ K, Return A b s x)
    (hlabel : K ⊆ arcA A b ∨ K ⊆ arcB A s ∨
      K ⊆ swap A.R ⁻¹' arcA A b ∨ K ⊆ swap A.R ⁻¹' arcB A s)
    (hinv : swap A.R '' K = K) {x : ℂ} (hxK : x ∈ K) :
    (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo b A.r,
      A.γ y' = A.R * conj (A.γ y) ∧ ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
    (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo A.c s,
      A.γ y' = -A.R * conj (A.γ y) ∧ ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
    (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo A.c s,
      A.γ y' = Complex.I * A.R * conj (A.γ y) ∧
      ‖A.γ y‖ ≤ 1 / Real.sqrt 2) ∨
    (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo b A.r,
      A.γ y' = Complex.I * A.R * conj (A.γ y) ∧
      ‖A.γ y‖ ≤ 1 / Real.sqrt 2) := by
  have hswapK : swap A.R x ∈ K := by
    have : swap A.R x ∈ swap A.R '' K := ⟨x, hxK, rfl⟩
    rwa [hinv] at this
  have hxD : x ∈ arcA A b ∪ arcB A s := by
    rcases hlabel with h | h | h | h
    · exact Or.inl (h hxK)
    · exact Or.inr (h hxK)
    · exact Or.inl (by
        have h2 : swap A.R (swap A.R x) ∈ arcA A b := h hswapK
        rwa [swap_twice A.unit] at h2)
    · exact Or.inr (by
        have h2 : swap A.R (swap A.R x) ∈ arcB A s := h hswapK
        rwa [swap_twice A.unit] at h2)
  have hxS : x ∈ swap A.R ⁻¹' arcA A b ∪
      swap A.R ⁻¹' arcB A s := by
    rcases hlabel with h | h | h | h
    · exact Or.inl (h hswapK)
    · exact Or.inr (h hswapK)
    · exact Or.inl (h hxK)
    · exact Or.inr (h hxK)
  exact reflection_of_interface u n (hRet x hxK).2.1 hxD hxS

/-! ### Abstract consistency of both branches

Label combinatorics plus `Blocks`, an abstract `Only`
family, and opposite wing signs exclude neither branch:
a chord carried by one label, and a chord split between a
direct and a swap label with an interface point.  Abstract
models only, not claimed `Return`-realizable; exclusion of
either branch must use genuine curve/package structure. -/

theorem label_branches_consistent :
    (∃ K A B C D : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      K = A ∪ B ∪ C ∪ D ∧ Disjoint A B ∧ Disjoint C D ∧
      K = A) ∧
    (∃ K A B C D : Set ℂ, IsCompact K ∧ IsConnected K ∧
      Blocks K (Metric.closedBall 0 1) 0 Complex.I ∧
      K = A ∪ B ∪ C ∪ D ∧ Disjoint A B ∧ Disjoint C D ∧
      K ≠ A ∧ K ≠ B ∧ K ≠ C ∧ K ≠ D ∧
      ∃ x ∈ K, x ∈ A ∧ x ∈ C) ∧
    Nested.Only {(0, 2, 0), (1, 3, 0)} 0 1 2 3 0 ∧
    Oppose (Ioo 0 1) (Ioo 2 3) (fun _ => -1) (fun _ => 1) := by
  have hchordK : (1 / 3 : ℂ) * Complex.I ∈ chord (1 / 3) := by
    refine ⟨by norm_num [Complex.ext_iff], ?_⟩
    simp [Real.sqrt_nonneg]
  have hright : (1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I ∈
      chord (1 / 3) := by
    refine ⟨by simp, ?_⟩
    have hre : ((1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I).re =
        1 / 2 := by simp
    rw [hre, abs_of_nonneg (by norm_num)]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hleft : (-1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I ∈
      chord (1 / 3) := by
    refine ⟨by simp, ?_⟩
    have hre : ((-1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I).re =
        -1 / 2 := by simp
    rw [hre, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  refine ⟨⟨chord (1 / 3), chord (1 / 3), ∅, ∅, ∅,
    isCompact_chord _, isConnected_chord _,
    blocks_chord (by norm_num) (by norm_num), by simp,
    by simp, by simp, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨chord (1 / 3),
      {x ∈ chord (1 / 3) | x.re ≤ 0}, ∅,
      {x ∈ chord (1 / 3) | 0 ≤ x.re}, ∅,
      isCompact_chord _, isConnected_chord _,
      blocks_chord (by norm_num) (by norm_num), ?_, by simp,
      by simp, ?_, ?_, ?_, ?_,
      ⟨(1 / 3 : ℂ) * Complex.I, hchordK, ⟨hchordK, by simp⟩,
        ⟨hchordK, by simp⟩⟩⟩
    · ext x
      simp only [mem_union, mem_empty_iff_false, or_false,
        mem_setOf_eq]
      constructor
      · intro hx
        rcases le_total x.re 0 with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, -⟩ | ⟨hx, -⟩) <;> exact hx
    · intro hcon
      have : (1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I ∈
          {x ∈ chord (1 / 3) | x.re ≤ 0} := hcon ▸ hright
      have hre : ((1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I).re =
          1 / 2 := by simp
      have h2 := this.2
      rw [hre] at h2
      norm_num at h2
    · intro hcon
      rw [hcon] at hchordK
      exact hchordK
    · intro hcon
      have : (-1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I ∈
          {x ∈ chord (1 / 3) | 0 ≤ x.re} := hcon ▸ hleft
      have hre : ((-1 / 2 : ℂ) + (1 / 3 : ℂ) * Complex.I).re =
          -1 / 2 := by simp
      have h2 := this.2
      rw [hre] at h2
      norm_num at h2
    · intro hcon
      rw [hcon] at hchordK
      exact hchordK
  · intro t ht _
    simp only [mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl ⟨fun x _ => by norm_num, fun y _ => by norm_num⟩

/-! ### No composable pairs: interface pairs form a matching

Composing two distinct reflections is a rotation
(`f_X ∘ f_A = i`, `f_B ∘ f_X = i`), so a composable second
pair would give exactly the quarter-turn contact `NoExtra`
forbids.  Hence a testing-arc point cannot have both a
same-arc and a cross-arc reflection partner: interface pairs
form a partial matching and there are no chains to iterate.
Producing a composable pair is equivalent to producing the
parent-producing interface `NoExtra` excludes — circular. -/

theorem not_left_both_reflection_partners (n : NoExtra A b s)
    {y y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo b A.r) (_hy₂ : y₂ ∈ Ioo A.c s) :
    ¬ (A.γ y₁ = A.R * conj (A.γ y) ∧
       A.γ y₂ = Complex.I * A.R * conj (A.γ y)) := by
  rintro ⟨h₁, h₂⟩
  apply n.1 y₁ hy₁
  refine ⟨y₂, ?_⟩
  rw [h₂, h₁]
  ring

theorem not_right_both_reflection_partners (n : NoExtra A b s)
    {y y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Ioo A.c s) (_hy₂ : y₂ ∈ Ioo b A.r) :
    ¬ (A.γ y₁ = -A.R * conj (A.γ y) ∧
       A.γ y₂ = Complex.I * A.R * conj (A.γ y)) := by
  rintro ⟨h₁, h₂⟩
  apply n.2 y₁ hy₁
  refine ⟨y₂, ?_⟩
  rw [h₂, h₁]
  ring

/-- The two cross-arc existentials are equivalent as bare
statements (involution symmetry); they differ only in which
interface point lies on the barrier. -/
theorem cross_reflection_iff :
    (∃ y ∈ Ioo b A.r, ∃ y' ∈ Ioo A.c s,
        A.γ y' = Complex.I * A.R * conj (A.γ y)) ↔
    (∃ y ∈ Ioo A.c s, ∃ y' ∈ Ioo b A.r,
        A.γ y' = Complex.I * A.R * conj (A.γ y)) := by
  have hsymm : ∀ z z' : ℂ,
      z' = Complex.I * A.R * conj z →
      z = Complex.I * A.R * conj z' := by
    intro z z' h
    have hc : ‖Complex.I * A.R‖ = 1 := by simp [A.unit]
    have := reflect_reflect hc z
    rw [show reflect (Complex.I * A.R) z = z' from h.symm] at this
    exact this.symm
  constructor
  · rintro ⟨y, hy, y', hy', h⟩
    exact ⟨y', hy', y, hy, hsymm _ _ h⟩
  · rintro ⟨y, hy, y', hy', h⟩
    exact ⟨y', hy', y, hy, hsymm _ _ h⟩

end SquarePeg.LabelBranches
end
