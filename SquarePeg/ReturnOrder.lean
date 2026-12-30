import SquarePeg.ReturnChord

/-! Strict descent and ordering from the two global comparison strips.
All geometric attachments and noncollapse estimates are inputs. -/
namespace SquarePeg.ReturnOrder

/-- A bounded parameter cannot repeatedly decrease by one fixed gap. -/
theorem bounded_descent {T : Type*} (c : T → ℝ) (u d : ℝ)
    (hd : 0 < d) (nonneg : ∀ t, 0 ≤ c t)
    (start : ∃ t, c t ≤ u)
    (step : ∀ t, c t ≤ u → ∃ t', c t' + d ≤ c t) : False := by
  have finite (n : ℕ) : ∃ t, c t + (n:ℝ)*d ≤ u := by
    induction n with
    | zero =>
      obtain ⟨t, ht⟩ := start
      refine ⟨t, ?_⟩
      simpa using ht
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      have hn : 0 ≤ (n:ℝ) := by positivity
      have hu : c t ≤ u := by linarith [mul_nonneg hn hd.le]
      obtain ⟨t', hs⟩ := step t hu
      refine ⟨t', ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (u/d)
  obtain ⟨t, ht⟩ := finite n
  have hlarge := (div_lt_iff₀ hd).mp hn
  linarith [nonneg t]

/-- The reversed diagonal and side comparisons exclude a carrier
last diagonal mark at or before the return.
The gap floor is needed only on probe families strictly before z. -/
theorem carrier_after {I E : Type*} (ci : I → ℝ) (ae be : E → ℝ) (z : ℝ)
    (nonneg : ∀ i, 0 ≤ ci i)
    (diag : ∀ i, ci i ≤ z → ∃ e, ae e < be e ∧ be e < ci i)
    (side : ∀ e, be e < z → ∃ j, ci j = ae e)
    (clearance : ∀ v, v < z → ∃ d, 0 < d ∧
      ∀ e, be e ≤ v → d ≤ be e - ae e) :
    ∀ i, z < ci i := by
  intro i
  by_contra! h
  obtain ⟨e, hab, hbc⟩ := diag i h
  obtain ⟨j, hj⟩ := side e (hbc.trans_le h)
  have hv : ci j < z := by linarith
  obtain ⟨d, hd, gap⟩ := clearance (ci j) hv
  apply bounded_descent ci (ci j) d hd nonneg ⟨j, le_rfl⟩
  intro t ht
  obtain ⟨r, har, hbr⟩ := diag t (ht.trans hv.le)
  obtain ⟨t', htr⟩ := side r (hbr.trans_le (ht.trans hv.le))
  have hg := gap r (hbr.le.trans ht)
  exact ⟨t', by linarith⟩

/-- A further comparison transfers a strict order to the source marks. -/
theorem transfer_after {S T : Type*} (a : S → ℝ) (c : T → ℝ) (z : ℝ)
    (target : ∀ t, z < c t)
    (cross : ∀ s, a s ≤ z → ∃ t, c t = a s) :
    ∀ s, z < a s := by
  intro s
  by_contra! h
  obtain ⟨t, ht⟩ := cross s h
  linarith [target t]

/-- Equality at the upper bound would force the opposite family beyond it. -/
theorem strict_upper {E R : Type*} (qe : E → ℝ) (qr : R → ℝ) (z : ℝ)
    (eb : ∀ e, qe e ≤ z) (rb : ∀ r, qr r ≤ z)
    (er : ∀ e, qe e = z → ∃ r, z < qr r)
    (re : ∀ r, qr r = z → ∃ e, z < qe e) :
    (∀ e, qe e < z) ∧ (∀ r, qr r < z) := by
  constructor
  · intro e
    apply lt_of_le_of_ne (eb e)
    intro he
    obtain ⟨r, hr⟩ := er e he
    exact (not_lt_of_ge (rb r)) hr
  · intro r
    apply lt_of_le_of_ne (rb r)
    intro hr
    obtain ⟨e, he⟩ := re r hr
    exact (not_lt_of_ge (eb e)) he

/-- Interchanging the hypotenuse endpoints interchanges the predicted apices. -/
theorem reverse_apex (B C : ℂ) :
    ((1-Complex.I)*C+(1+Complex.I)*B)/2 =
      B+C-((1-Complex.I)*B+(1+Complex.I)*C)/2 := by
  ring


/-- A reversed-diagonal comparison forces the protected auxiliary
observer strictly after the common return. Geometry is an input. -/
theorem auxiliary_after {X E : Type*} (c : X → ℝ) (a b : E → ℝ) (z : ℝ)
    (after : ∀ e, z < a e)
    (cross : ∀ x, c x ≤ z → ∃ e, a e < b e ∧ b e < c x) :
    ∀ x, z < c x := by
  intro x
  by_contra! h
  obtain ⟨e, hab, hbc⟩ := cross x h
  linarith [after e]

/-- Upper diagonal escape also makes the remaining forward side gap small. -/
theorem auxiliary_gap {b c d : ℝ} (bc : b < c) (cd : c < d)
    (db : d < b+1) : 0 < d-c ∧ d-c < 1-(c-b) := by
  constructor <;> linarith

end SquarePeg.ReturnOrder
