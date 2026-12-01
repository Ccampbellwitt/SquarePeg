import SquarePeg.DefectBridge

namespace SquarePeg

noncomputable def secantSlope (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (f b-f a)/(b-a)

theorem secant_sub (F G : ℝ → ℝ) (a b : ℝ) :
    secantSlope (fun x => F x-G x) a b =
      secantSlope F a b-secantSlope G a b := by
  unfold secantSlope
  rw [← sub_div]
  congr 1
  ring

theorem secant_lower (F : ℝ → ℝ) (a b K : ℝ)
    (hab : a < b)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|) :
    -K ≤ secantSlope F a b := by
  unfold secantSlope
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  have h := hF b a
  rw [abs_of_pos (sub_pos.mpr hab)] at h
  linarith only [(abs_le.mp h).1]

theorem ordered_secant_noncollapse (F G : ℝ → ℝ)
    (a w : ℕ → ℝ) (C K J : ℝ)
    (hC : 0 ≤ C) (hw : ∀ n, 0 < w n)
    (ha : ∀ n, a (n+1) < a n)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|)
    (hG : ∀ x y, |G x-G y| ≤ J*|x-y|)
    (hmonoF : ∀ x y z, x < y → y < z →
      secantSlope F x y ≤ secantSlope F y z)
    (hmonoG : ∀ x y z, x < y → y < z →
      secantSlope G x y ≤ secantSlope G y z)
    (hstep : ∀ n, w n ≤ w (n+1)*(1+C*
      |secantSlope (fun x => F x-G x) (a (n+2)) (a (n+1)) -
       secantSlope (fun x => F x-G x) (a (n+1)) (a n)|))
    (hlim : Filter.Tendsto w Filter.atTop (nhds 0)) : False := by
  apply bv_potential_noncollapse w
    (fun n => secantSlope F (a (n+1)) (a n))
    (fun n => secantSlope G (a (n+1)) (a n))
    C (-K) (-J) hC hw
  · intro n
    exact hmonoF _ _ _ (ha (n+1)) (ha n)
  · intro n
    exact hmonoG _ _ _ (ha (n+1)) (ha n)
  · intro n
    exact secant_lower F _ _ K (ha n) hF
  · intro n
    exact secant_lower G _ _ J (ha n) hG
  · intro n
    have h := hstep n
    rw [secant_sub, secant_sub] at h
    exact h
  · exact hlim

end SquarePeg


namespace SquarePeg

/-- The area bound for a chord-closed arc, after comparison
with a simple crosscut in a disk of radius r. The crosscut
term is bounded by r times its length divided by two. -/
theorem crosscut_area_detour_bound (a r len : ℝ)
    (hr : 0 < r)
    (h : a ≤ Real.pi * r^2 + r * len / 2) :
    2 * (a - Real.pi * r^2) / r ≤ len := by
  apply (div_le_iff₀ hr).2
  linarith only [h]

/-- A concentration larger than twice the disk area forces
a positive inverse-radius detour length. -/
theorem crosscut_area_inverse_radius (a r len : ℝ)
    (hr : 0 < r)
    (ha : 2 * Real.pi * r^2 ≤ a)
    (h : a ≤ Real.pi * r^2 + r * len / 2) :
    a / r ≤ len := by
  apply (div_le_iff₀ hr).2
  linarith only [ha,h]

/-- The error from two short transverse paths and a thin
sector area can be made small independently of the arc length. -/
theorem conformal_sector_primitive_error (err area l1 l2 M eps : ℝ)
    (hM : 0 ≤ M) (heps : 0 ≤ eps)
    (harea : area ≤ eps)
    (hl1 : M * l1 ≤ eps) (hl2 : M * l2 ≤ eps)
    (h : |err| ≤ area + M*l1 + M*l2) :
    |err| ≤ 3*eps := by
  linarith only [h,harea,hl1,hl2]

end SquarePeg


namespace SquarePeg

/-- Area comparison on consecutive collar sectors telescopes.
The middle bridge terms disappear, irrespective of their size. -/
theorem mixed_collar_two_sector_telescope
    (a1 a2 b1 b2 j0 j1 j2 e1 e2 : ℝ)
    (h1 : a1-b1+j1-j0=e1)
    (h2 : a2-b2+j2-j1=e2) :
    (a1+a2)-(b1+b2)+j2-j0=e1+e2 := by
  linarith only [h1,h2]

/-- A disjoint-area budget and only the two endpoint bridge
terms control the resulting signed integral discrepancy. -/
theorem mixed_collar_endpoint_budget (a b j0 j1 e area eps : ℝ)
    (he : |e| ≤ area)
    (h0 : |j0| ≤ eps) (h1 : |j1| ≤ eps)
    (h : a-b+j1-j0=e) :
    |a-b| ≤ area+2*eps := by
  obtain ⟨hel,heu⟩ := abs_le.mp he
  obtain ⟨h0l,h0u⟩ := abs_le.mp h0
  obtain ⟨h1l,h1u⟩ := abs_le.mp h1
  exact abs_le.mpr ⟨by linarith only [h,hel,h0l,h1u],
    by linarith only [h,heu,h0u,h1l]⟩

/-- Removing at most two end pieces of a concatenation preserves
a small total increment if the middle portion is controlled. -/
theorem mixed_collar_partial_piece_budget (a b c E h : ℝ)
    (ha : |a| ≤ h) (hb : |b| ≤ E) (hc : |c| ≤ h) :
    |a+b+c| ≤ E+2*h := by
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  obtain ⟨hbl,hbu⟩ := abs_le.mp hb
  obtain ⟨hcl,hcu⟩ := abs_le.mp hc
  exact abs_le.mpr ⟨by linarith only [hal,hbl,hcl],
    by linarith only [hau,hbu,hcu]⟩

end SquarePeg


namespace SquarePeg

/-- If both discrete endpoints are uniformly matched, their
increments differ by at most twice the matching error. -/
theorem synchronized_collar_increment_bound (a b c d eps : ℝ)
    (ha : |a-c| ≤ eps) (hb : |b-d| ≤ eps) :
    |(b-a)-(d-c)| ≤ 2 * eps := by
  obtain ⟨hal,hau⟩ := abs_le.mp ha
  obtain ⟨hbl,hbu⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [hal,hau,hbl,hbu],
    by linarith only [hal,hau,hbl,hbu]⟩

/-- A matched signed concentration cannot reverse sign if
the increment discrepancy is less than half its magnitude. -/
theorem synchronized_collar_positive_transfer (a b eps c : ℝ)
    (hc : 0 < c) (ha : c ≤ a)
    (he : |a-b| ≤ eps) (hm : eps < c/2) :
    c/2 < b := by
  have h := (abs_le.mp he).2
  linarith only [ha,h,hm]

/-- The corresponding negative signed concentration transfers
with the same strict margin. -/
theorem synchronized_collar_negative_transfer (a b eps c : ℝ)
    (hc : 0 < c) (ha : a ≤ -c)
    (he : |a-b| ≤ eps) (hm : eps < c/2) :
    b < -c/2 := by
  have h := (abs_le.mp he).1
  linarith only [ha,h,hm]

/-- Selecting a side of smallest oscillation controls the
chosen horizontal increment without summing over pieces. -/
theorem synchronized_collar_min_choice (a b e : ℝ)
    (h : min a b ≤ e) : a ≤ e ∨ b ≤ e := by
  by_cases hab : a ≤ b
  · left
    simpa [min_eq_left hab] using h
  · right
    have hba : b ≤ a := le_of_lt (lt_of_not_ge hab)
    simpa [min_eq_right hba] using h

end SquarePeg


namespace SquarePeg

/-- Finite-grid sector errors telescope over any block. The
cumulative budget B records the sum of nonnegative area errors.
No factor depending on the number of sectors is introduced. -/
theorem synchronized_collar_block_budget
    (S T J B : ℕ → ℝ)
    (hstep : ∀ i : ℕ,
      |(S (i+1)-S i)-(T (i+1)-T i)+J (i+1)-J i|
        ≤ B (i+1)-B i)
    (a n : ℕ) :
    |(S (a+n)-S a)-(T (a+n)-T a)+J (a+n)-J a|
      ≤ B (a+n)-B a := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Nat.add_succ]
    obtain ⟨hl,hu⟩ := abs_le.mp ih
    obtain ⟨sl,su⟩ := abs_le.mp (hstep (a+n))
    exact abs_le.mpr ⟨by linarith only [hl,sl], by linarith only [hu,su]⟩

/-- Whole-block signed increments are matched up to the total
area budget and the two endpoint bridge integrals. -/
theorem synchronized_collar_block_matching
    (S T J B : ℕ → ℝ)
    (hstep : ∀ i : ℕ,
      |(S (i+1)-S i)-(T (i+1)-T i)+J (i+1)-J i|
        ≤ B (i+1)-B i)
    (a n : ℕ) (area eps : ℝ)
    (harea : B (a+n)-B a ≤ area)
    (hstart : |J a| ≤ eps) (hend : |J (a+n)| ≤ eps) :
    |(S (a+n)-S a)-(T (a+n)-T a)| ≤ area+2*eps := by
  have h := synchronized_collar_block_budget S T J B hstep a n
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨jl,ju⟩ := abs_le.mp hstart
  obtain ⟨kl,ku⟩ := abs_le.mp hend
  exact abs_le.mpr
    ⟨by linarith only [hl, harea, jl, ku],
      by linarith only [hu, harea, ju, kl]⟩

/-- An explicit sign-preserving transfer for either direction of
a nonvanishing block increment. -/
theorem synchronized_collar_block_absolute_transfer
    (a b eps c : ℝ)
    (hc : 0 < c) (ha : c ≤ |a|)
    (he : |a-b| ≤ eps) (hm : eps < c/2) :
    (c/2 < a ∧ c/2 < b) ∨ (a < -(c/2) ∧ b < -(c/2)) := by
  by_cases h : 0 ≤ a
  · rw [abs_of_nonneg h] at ha
    exact Or.inl ⟨by linarith only [ha,hc],
      synchronized_collar_positive_transfer a b eps c hc ha he hm⟩
  · have hn : a < 0 := lt_of_not_ge h
    rw [abs_of_neg hn] at ha
    have han : a ≤ -c := by linarith only [ha]
    exact Or.inr ⟨by linarith only [han,hc],
      by linarith only [synchronized_collar_negative_transfer a b eps c hc han he hm]⟩

end SquarePeg


namespace SquarePeg

/-- Two values confined to one open phase cell differ
by strictly less than its width. -/
theorem connector_continuation_cell_oscillation
    (l h a b : ℝ)
    (ha₁ : l < a) (ha₂ : a < l+h)
    (hb₁ : l < b) (hb₂ : b < l+h) :
    |a-b| < h := by
  exact abs_lt.mpr ⟨by linarith only [ha₁,hb₂],
    by linarith only [ha₂,hb₁]⟩

/-- On a single cell, the defect plus the anchor phase
has oscillation less than the mesh at every pair of times. -/
theorem connector_continuation_defect_oscillation
    (l h a₀ a₁ D₀ D₁ : ℝ)
    (ha₁ : l < a₀+D₀) (ha₂ : a₀+D₀ < l+h)
    (hb₁ : l < a₁+D₁) (hb₂ : a₁+D₁ < l+h) :
    |(D₁-D₀)+(a₁-a₀)| < h := by
  have he : (D₁-D₀)+(a₁-a₀)=(a₁+D₁)-(a₀+D₀) := by ring
  rw [he]
  exact connector_continuation_cell_oscillation l h _ _ hb₁ hb₂ ha₁ ha₂

/-- A nonzero positive shift cannot preserve a cell-degree
sequence that has a largest occupied index. The largest
index is supplied as a hypothesis; degree is not formalized. -/
theorem connector_monodromy_maximal_cell
    (D : ℤ → ℤ) (k m : ℤ)
    (hm : 0 < m) (hk : D k ≠ 0)
    (hmax : ∀ j : ℤ, k < j → D j = 0)
    (hshift : ∀ j : ℤ, D (j+m) = D j) :
    False := by
  have hj : k < k+m := by omega
  exact hk ((hshift k).symm.trans (hmax (k+m) hj))

/-- The phase-cell degree distribution cannot be invariant
under a negative shift either, if it has a largest index. -/
theorem connector_monodromy_negative_cell
    (D : ℤ → ℤ) (k m : ℤ)
    (hm : m < 0) (hk : D k ≠ 0)
    (hmax : ∀ j : ℤ, k < j → D j = 0)
    (hshift : ∀ j : ℤ, D (j+m) = D j) :
    False := by
  have hj : k < k-m := by omega
  have he : k-m+m=k := by omega
  have hs := hshift (k-m)
  rw [he] at hs
  exact hk (hs.trans (hmax (k-m) hj))

end SquarePeg


namespace SquarePeg

/-- A bounded real lift cannot track a nonzero integer
translation for arbitrarily many repetitions. The lift
identities at two endpoint solutions are scalar hypotheses. -/
theorem opposite_index_repetition_bound
    (l₀ l₁ a₀ a₁ b₀ b₁ m N M A : ℝ)
    (h₀ : l₀=a₀) (h₁ : l₁=a₁+N*m)
    (hc : l₁-b₁=l₀-b₀)
    (hb₀ : |b₀| ≤ M) (hb₁ : |b₁| ≤ M)
    (ha₀ : |a₀| ≤ A) (ha₁ : |a₁| ≤ A) :
    |N*m| ≤ 2*M+2*A := by
  obtain ⟨bl₀,bu₀⟩ := abs_le.mp hb₀
  obtain ⟨bl₁,bu₁⟩ := abs_le.mp hb₁
  obtain ⟨al₀,au₀⟩ := abs_le.mp ha₀
  obtain ⟨al₁,au₁⟩ := abs_le.mp ha₁
  exact abs_le.mpr ⟨by linarith only [h₀,h₁,hc,bu₀,bl₁,al₀,au₁],
    by linarith only [h₀,h₁,hc,bl₀,bu₁,au₀,al₁]⟩

/-- If the winding-index difference is a nonzero integer,
N repetitions accumulate at least N turns of lift. -/
theorem opposite_index_integer_growth (m : ℤ) (N : ℝ)
    (hm : m ≠ 0) (hN : 0 ≤ N) :
    N ≤ |N*(m:ℝ)| := by
  have hi : (1:ℤ) ≤ |m| := by
    by_cases hs : 0 ≤ m
    · rw [abs_of_nonneg hs]
      omega
    · rw [abs_of_neg (lt_of_not_ge hs)]
      omega
  have hr : (1:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast hi
  rw [abs_mul,abs_of_nonneg hN]
  nlinarith only [mul_le_mul_of_nonneg_left hr hN]

/-- A finite repetition count larger than the two lift
budgets already contradicts a nonzero index difference. -/
theorem opposite_index_finite_contradiction (N M A : ℝ) (m : ℤ)
    (hm : m ≠ 0) (hN : 0 ≤ N) (hlarge : 2*M+2*A < N)
    (hbound : |N*(m:ℝ)| ≤ 2*M+2*A) : False := by
  have h := opposite_index_integer_growth m N hm hN
  linarith only [hlarge,hbound,h]

end SquarePeg
