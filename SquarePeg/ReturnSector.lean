import SquarePeg.CapSector

/-! At a maximal middle mark, rotate to C = (m,0).
Write A = C + (x,y), B = C + (x-y,x+y). -/
noncomputable section
namespace SquarePeg.ReturnSector

def score (a b c d : ℝ) := a*c + b*d - (a*d - b*c)

theorem corner (m x y : ℝ) :
    score (m+x) y (m+x-y) (x+y) = m*(m+x-y) := by
  unfold score
  ring

theorem outward {m x y : ℝ} (hm : 0 < m) (dir : y ≤ x) :
    m^2 ≤ score (m+x) y (m+x-y) (x+y) := by
  rw [corner]
  nlinarith [mul_nonneg hm.le (sub_nonneg.mpr dir)]

theorem incompatible {m x y K a b ε : ℝ} (hm : 0 < m) (dir : y ≤ x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ca : a ≤ K*m) (cb : b ≤ K*m)
    (pe : 0 ≤ ε) (margin : ε*K^2 < 1)
    (upper : score (m+x) y (m+x-y) (x+y) ≤ ε*(a*b)) : False := by
  have bound := mul_le_mul_of_nonneg_left
    (mul_le_mul ca cb hb (ha.trans ca)) pe
  have strict := mul_lt_mul_of_pos_right margin (sq_pos_of_pos hm)
  nlinarith [le_trans (outward hm dir) (le_trans upper bound)]

theorem radial_gap {m w q N σ δ : ℝ}
    (ret : σ ≤ w - m) (sep : δ ≤ q - w) (cap : q ≤ N) :
    σ + δ ≤ N - m := by linarith

/-- Real coordinates of Q and A in the support frame of section 6. -/
theorem moving_dot (m p z d c : ℝ) :
    (m+p)*(m+z-(d+c)) + z*(c-p-d) =
      m*(m+p-z) - (m+p+z)*(d+c) + 2*z*(m+c) := by ring

/-- The angular error has already been bounded on missed chords.
No assumption of a uniform distance to the boundary enters here. -/
theorem transverse {m b d c E : ℝ} (hb : 0 < b) (hc : 0 ≤ m+c)
    (upper : d+c ≤ b → (m+b)*(m+b-(d+c)) + b*(c-b-d) ≤ E) :
    b < d+c ∨ m^2 - E ≤ (m+2*b)*(d+c) := by
  by_cases h : b < d+c
  · exact Or.inl h
  right
  have u := upper (le_of_not_gt h)
  rw [moving_dot] at u
  nlinarith [mul_nonneg hb.le hc]

theorem strong_transverse {m b d c E : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hc : 0 ≤ m+c) (small : (m+2*b)*b < m^2 - E)
    (upper : d+c ≤ b → (m+b)*(m+b-(d+c)) + b*(c-b-d) ≤ E) :
    (b^2 + b^2)/2 < b*(d+c) := by
  rcases transverse hb hc upper with h | h
  · nlinarith [mul_lt_mul_of_pos_left h hb]
  have h' : b < d+c := by
    by_contra! bad
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad (by linarith : 0 ≤ m+2*b)))
      (small.trans_le h)
  nlinarith [mul_lt_mul_of_pos_left h' hb]

/-- The angular band in the outgoing argument. The sector bounds at
A and Q are needed only when the corresponding real part is positive. -/
theorem outgoing_gap {x y u v : ℝ} (hx : 0 < x) (hy : y ≤ 0)
    (band : 0 < x+y) (hv : 0 ≤ v)
    (apex : 0 < x+v-y → x+y-u ≤ 0)
    (prediction : 0 < u → u ≤ v) :
    0 < x+v-u ∧ x+v-u < u+v-y := by
  have a := apex (by linarith)
  have b := prediction (by linarith)
  constructor <;> linarith

/-- At the maximum of a cone on the incoming projection, if A
falls at or below the real axis then B is inside the missing sector.
The displacement from C to A is (p,q). -/
theorem incoming_gap {x y p q : ℝ} (hx : 0 < x) (cone : x ≤ y)
    (dir : 0 ≤ p+q) (apex : y+q ≤ 0) :
    0 < y+p+q ∧ y+p+q < x+p-q := by
  constructor <;> linarith

/-- The excess vanishes at either end of the marked diagonal. -/
theorem chord_excess {A B C Q Y : ℂ} {μ : ℝ}
    (hc : C = A + Complex.I * (B - A)) (hq : Q = B + C - A)
    (hy : Y = A + (μ : ℂ) * (Q - A)) :
    ‖B-Y‖^2 = ‖C-Y‖^2 ∧
    ‖B-C‖^2 - 2 * ‖B-Y‖^2 = 4 * μ * (1-μ) * ‖B-A‖^2 := by
  rw [hy,hq,hc]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im]
  constructor <;> ring

/-- Only the earlier pairs specified by the relation are tested.
The observer can change with ε, but the compact positive-side family is fixed.
The mark is separated from A pointwise, so the zero occurs at Q. -/
theorem observer_contact {K : Type*} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {A B C Q Y : K → ℂ} {μ : K → ℝ} {Γ : Set ℂ}
    {earlier : ℂ → ℂ → ℂ → Prop}
    (cb : Continuous B) (cc : Continuous C) (cy : Continuous Y)
    (hc : ∀ k, C k = A k + Complex.I * (B k - A k))
    (hq : ∀ k, Q k = B k + C k - A k)
    (hy : ∀ k, Y k = A k + (μ k : ℂ) * (Q k - A k))
    (bd : ∀ k, Y k ∈ Γ) (side : ∀ k, 0 < ‖B k - A k‖)
    (mark : ∀ k, 0 < μ k ∧ μ k ≤ 1)
    (order : ∀ k, earlier (B k) (C k) (Y k))
    (small : ∀ ε : ℝ, 0 < ε → ∃ R ∈ Set.range Y, ∀ b c : ℂ,
      earlier b c R → ‖b-R‖^2 = ‖c-R‖^2 → ‖b-c‖^2 - 2 * ‖b-R‖^2 < ε) :
    ∃ k, Q k = Y k ∧ Q k ∈ Γ ∧ 0 < ‖B k - A k‖ := by
  let e : K → ℝ := fun k => ‖B k-C k‖^2 - 2 * ‖B k-Y k‖^2
  have ce : Continuous e :=
    ((cb.sub cc).norm.pow 2).sub (continuous_const.mul ((cb.sub cy).norm.pow 2))
  obtain ⟨k,_,best⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ce.continuousOn
  have low : e k ≤ 0 := by
    by_contra! pos
    obtain ⟨_,⟨v,rfl⟩,bound⟩ := small (e k) pos
    have equal := (chord_excess (hc v) (hq v) (hy v)).1
    exact (not_lt.mpr (best (Set.mem_univ v))) (bound _ _ (order v) equal)
  have hit : μ k = 1 := by
    refine le_antisymm (mark k).2 (le_of_not_gt ?_)
    intro lt
    have pos := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (mark k).1)
      (sub_pos.mpr lt)) (sq_pos_of_pos (side k))
    unfold e at low
    rw [(chord_excess (hc k) (hq k) (hy k)).2] at low
    exact (not_lt.mpr low) pos
  have eq : Q k = Y k := by
    rw [hy k,hit,Complex.ofReal_one,one_mul]
    ring
  exact ⟨k,eq,eq.symm ▸ bd k,side k⟩

/-- The right-angle error and the equal-distance error combine to
give the product of distances to the two possible square corners. -/
theorem observer_residual {A B C Q R : ℂ}
    (hc : C = A + Complex.I * (B - A)) (hq : Q = B + C - A) :
    (‖B-R‖^2 + ‖C-R‖^2 - 2*‖B-A‖^2)^2 + (‖B-R‖^2 - ‖C-R‖^2)^2 =
      4*‖A-R‖^2*‖Q-R‖^2 := by
  have aux (v w : ℂ) :
      (‖w+v‖^2 + ‖w+Complex.I*v‖^2 - 2*‖v‖^2)^2 +
        (‖w+v‖^2 - ‖w+Complex.I*v‖^2)^2 =
      4*‖w‖^2*‖w+v+Complex.I*v‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.I_re,Complex.I_im]
    ring
  rw [show B-R = A-R+(B-A) by ring,
    show C-R = A-R+Complex.I*(B-A) by rw [hc]; ring,
    show Q-R = A-R+(B-A)+Complex.I*(B-A) by rw [hq,hc]; ring]
  exact aux (B-A) (A-R)

/-- The connectedness assumption is on the right-angle set itself.
Avoiding the apex excludes the other zero of the product. -/
theorem quarter_contact {K : Type*} [TopologicalSpace K] [PreconnectedSpace K]
    {A B C Q R : K → ℂ} {Γ : Set ℂ}
    (cb : Continuous B) (cc : Continuous C) (cr : Continuous R)
    (hc : ∀ k, C k = A k + Complex.I * (B k - A k))
    (hq : ∀ k, Q k = B k + C k - A k)
    (bd : ∀ k, R k ∈ Γ) (side : ∀ k, 0 < ‖B k - A k‖)
    (apart : ∀ k, A k ≠ R k)
    (circle : ∀ k, ‖B k-R k‖^2 + ‖C k-R k‖^2 = 2*‖B k-A k‖^2)
    (i j : K) (low : ‖B i-R i‖^2 ≤ ‖C i-R i‖^2)
    (high : ‖C j-R j‖^2 ≤ ‖B j-R j‖^2) :
    ∃ k, Q k = R k ∧ Q k ∈ Γ ∧ 0 < ‖B k-A k‖ := by
  let f (k : K) := ‖B k-R k‖^2 - ‖C k-R k‖^2
  have cf : Continuous f := ((cb.sub cr).norm.pow 2).sub ((cc.sub cr).norm.pow 2)
  obtain ⟨k,_,eq⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ i)
    (Set.mem_univ j) cf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f i) (f j) from ⟨sub_nonpos.mpr low,sub_nonneg.mpr high⟩)
  have e := observer_residual (R := R k) (hc k) (hq k)
  change ‖B k-R k‖^2 - ‖C k-R k‖^2 = 0 at eq
  rw [circle k,sub_self,eq] at e
  have hit : Q k = R k := by
    by_contra ne
    have ha := norm_pos_iff.mpr (sub_ne_zero.mpr (apart k))
    have hq' := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    have pos := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (sq_pos_of_pos ha))
      (sq_pos_of_pos hq')
    linarith only [e,pos]
  exact ⟨k,hit,hit.symm ▸ bd k,side k⟩

end SquarePeg.ReturnSector
