import SquarePeg.ArcReturnThrough

/-! A through-chord cannot have both predictions strictly inside a thin
slit annulus at a center opposite the slit. Decimal constants are rational. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O U V : ℂ}

theorem slit_antipode {d m δ : ℝ} (p : 0 < d) (s : 0 < δ) (h : 2*δ ≤ d)
    (r : (d/2)^2 + m^2 = 1) (o : (δ-d/2)^2 + m^2 = 0.995^2)
    (q : 0.99^2 < (d/2)^2 + (d-m)^2) (t : (d/2)^2 + (d-m)^2 < 1) :
    δ^2 + (d-2*m)^2 < 0.0163^2 := by
  have a : δ*(d-δ) = 0.009975 := by linarith only [r,o]
  have b : 0.19 < d := by
    by_contra! w
    linarith only [r,o,sq_nonneg (δ-d/2),pow_le_pow_left₀ p.le w 2]
  have w : 0 < d*(2*m-d) := by linarith only [r,t]
  have n : d*(2*m-d) < 0.0199 := by linarith only [r,q]
  have k := pos_of_mul_pos_right w p.le
  have m1 : 1.41 < 2*m := by
    by_contra! g
    have u : d < 1.41 := by linarith only [g,k]
    linarith only [r,pow_le_pow_left₀ p.le u.le 2,pow_le_pow_left₀ (by linarith only [k,p]) g 2]
  have d1 : 1.38 < d := by
    by_contra! g
    linarith only [n,g,mul_lt_mul_of_pos_left m1 p,mul_nonneg (sub_nonneg.mpr b.le) (sub_nonneg.mpr g)]
  have a1 : 2*m-d < 0.0145 := by
    by_contra! g
    linarith only [n,mul_le_mul_of_nonneg_left g p.le,d1]
  have z : δ < 0.015 := by
    by_contra! g
    linarith only [a,g,mul_lt_mul_of_pos_left (show 0.69 < d-δ by linarith only [d1,h]) s]
  have z1 : δ < 0.0074 := by
    by_contra! g
    linarith only [a,g,mul_lt_mul_of_pos_left (show 1.365 < d-δ by linarith only [d1,z]) s]
  linarith only [pow_le_pow_left₀ s.le z1.le 2,pow_le_pow_left₀ k.le a1.le 2]

theorem slit_coordinates {x m d s : ℝ} (sp : 0 < s) (sd : s < d)
    (op : (x+s)^2 + m^2 = 0.995^2)
    (u : x^2 + m^2 ≤ 1) (v : (x+d)^2 + m^2 ≤ 1)
    (u1 : s ≤ 1.5 → x^2 + m^2 = 0.99^2 ∨ x^2 + m^2 = 1)
    (v1 : d-s ≤ 1.5 → (x+d)^2 + m^2 = 0.99^2 ∨ (x+d)^2 + m^2 = 1)
    (y1 : 0.99^2 < x^2 + (d-m)^2) (y2 : x^2 + (d-m)^2 < 1)
    (q1 : 0.99^2 < (x+d)^2 + (d-m)^2) (q2 : (x+d)^2 + (d-m)^2 < 1)
    (yc : 0.0163^2 ≤ (2*x+s)^2 + (d-2*m)^2)
    (qc : 0.0163^2 ≤ (2*x+d+s)^2 + (d-2*m)^2) :
    False := by
  have p := sp.trans sd
  have l : d < 1.5 := by
    by_contra! g
    linarith only [u,q2,pow_le_pow_left₀ (by norm_num) g 2,sq_nonneg (x+d/2),sq_nonneg (m-d/2)]
  have eq : x^2 + m^2 = 1 ∧ (x+d)^2 + m^2 = 1 := by
    rcases u1 (by linarith only [sd,l]) with a|a <;> rcases v1 (by linarith only [sp,l]) with b|b
    · have e : 2*x+d = 0 := by
        apply (mul_eq_zero.mp (show d*(2*x+d) = 0 by linarith only [a,b])).resolve_left p.ne'
      linarith only [op,a,mul_pos sp (sub_pos.mpr sd),congrArg (s * ·) e]
    · exfalso; linarith only [a,b,y1,q2]
    · exfalso; linarith only [a,b,q1,y2]
    · exact ⟨a,b⟩
  obtain ⟨a,b⟩ := eq
  have e : 2*x+d = 0 := by
    apply (mul_eq_zero.mp (show d*(2*x+d) = 0 by linarith only [a,b])).resolve_left p.ne'
  have f : x = -(d/2) := by linarith only [e]
  subst x
  have r : (d/2)^2 + m^2 = 1 := by linarith only [a]
  have q : 0.99^2 < (d/2)^2 + (d-m)^2 := by linarith only [y1]
  have t : (d/2)^2 + (d-m)^2 < 1 := by linarith only [y2]
  rcases le_total (2*s) d with k|k
  · linarith only [qc,slit_antipode p sp k r (by linarith only [op]) q t]
  · linarith only [yc,slit_antipode p (sub_pos.mpr sd) (by linarith only [k]) r (by linarith only [op]) q t]


structure SlitBounds (γ : Circle → ℂ) (ρ : ℂ → ℝ) (O : ℂ) : Prop where
  radius : ‖O‖ = 0.995
  outer : ∀ z, ‖γ z‖ ≤ 1
  near : ∀ z, ‖O-γ z‖ ≤ 1.5 → ‖γ z‖ = 0.99 ∨ ‖γ z‖ = 1
  inside : ∀ Q, 0 < ρ Q → 0.99 < ‖Q‖ ∧ ‖Q‖ < 1 ∧ 0.0163 ≤ ‖O+Q‖

theorem SlitBounds.no_pair (b : SlitBounds γ ρ O) {p : PairSpace}
    (h : Through γ O p)
    (y : 0 < ρ (third (γ p.1) (γ p.2))) (q : 0 < ρ (fourth (γ p.1) (γ p.2))) :
    False := by
  obtain ⟨a,ap,e⟩ := h
  let U := γ p.1
  let V := γ p.2
  change V = U + (a:ℂ)*(O-U) at e
  change 0 < ρ (third U V) at y
  change 0 < ρ (fourth U V) at q
  have n : O-U ≠ 0 := by
    intro eq
    have t := b.near p.1 (by change ‖O-U‖ ≤ 1.5; rw [eq,norm_zero]; norm_num)
    change ‖U‖ = 0.99 ∨ ‖U‖ = 1 at t
    rw [← sub_eq_zero.mp eq,b.radius] at t
    norm_num at t
  let s := ‖O-U‖
  let d := a*s
  have sp : 0 < s := norm_pos_iff.mpr n
  have sd : s < d := lt_mul_of_one_lt_left sp ap
  let A := (s:ℂ)/(O-U)
  have au : ‖A‖ = 1 := by
    rw [show A = (s:ℂ)/(O-U) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos sp,div_self sp.ne']
  have ao : A*(O-U) = (s:ℂ) := div_mul_cancel₀ _ n
  have av : A*(V-U) = (d:ℂ) := by
    rw [e,add_sub_cancel_left,mul_left_comm,ao]
    exact (Complex.ofReal_mul a s).symm
  have o1 : A*O = A*U + (s:ℂ) := by rw [← ao,mul_sub]; ring
  have v1 : A*V = A*U + (d:ℂ) := by rw [← av,mul_sub]; ring
  have y1 : A*(third U V) = A*U + Complex.I*(d:ℂ) := by
    rw [third,mul_add,mul_left_comm A Complex.I,av]
  have q1 : A*(fourth U V) = A*U + (d:ℂ) + Complex.I*(d:ℂ) := by
    rw [fourth,mul_add,mul_left_comm A Complex.I,av,v1]
  let x := (A*U).re
  let m := -(A*U).im
  have n2 (Z : ℂ) : ‖Z‖^2 = (A*Z).re^2 + (A*Z).im^2 := by
    calc ‖Z‖^2 = ‖A*Z‖^2 := by rw [norm_mul,au,one_mul]
         _ = _ := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have eu : ‖U‖^2 = x^2 + m^2 := by rw [n2]; unfold x m; ring
  have ev : ‖V‖^2 = (x+d)^2 + m^2 := by
    rw [n2,v1,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    unfold x m; ring
  have ey : ‖third U V‖^2 = x^2 + (d-m)^2 := by
    rw [n2,y1,Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    unfold x m; ring
  have eq : ‖fourth U V‖^2 = (x+d)^2 + (d-m)^2 := by
    rw [n2,q1]
    simp only [Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    unfold x m; ring
  have cyo : ‖O+third U V‖^2 = (2*x+s)^2 + (d-2*m)^2 := by
    rw [n2,mul_add,o1,y1]
    simp only [Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    unfold x m; ring
  have cqo : ‖O+fourth U V‖^2 = (2*x+d+s)^2 + (d-2*m)^2 := by
    rw [n2,mul_add,o1,q1]
    simp only [Complex.add_re,Complex.add_im,Complex.I_mul_re,Complex.I_mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    unfold x m; ring
  obtain ⟨i,j,k⟩ := b.inside _ y
  obtain ⟨l,r,z⟩ := b.inside _ q
  have near (t) (p : ‖O-γ t‖ ≤ 1.5) : ‖γ t‖^2 = 0.99^2 ∨ ‖γ t‖^2 = 1 := by
    rcases b.near t p with g|g
    · left; rw [g]
    · right; rw [g,one_pow]
  have outer (t) : ‖γ t‖^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (b.outer t) 2
  apply slit_coordinates (x := x) (m := m) sp sd
  · rw [← b.radius,n2,o1,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im]
    unfold x m; ring
  · rw [← eu]; exact outer p.1
  · rw [← ev]; exact outer p.2
  · intro w; rw [← eu]; exact near p.1 w
  · intro w
    rw [← ev]
    apply near p.2
    change ‖O-V‖ ≤ 1.5
    have dif : A*(V-O) = (↑(d-s):ℂ) := by rw [mul_sub,v1,o1,Complex.ofReal_sub]; ring
    rw [norm_sub_rev,← one_mul ‖V-O‖,← au,← norm_mul,dif,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr sd)]
    exact w
  · rw [← ey]; exact pow_lt_pow_left₀ i (by norm_num) (by decide : 2 ≠ 0)
  · rw [← ey]; simpa using pow_lt_pow_left₀ j (norm_nonneg _) (by decide : 2 ≠ 0)
  · rw [← eq]; exact pow_lt_pow_left₀ l (by norm_num) (by decide : 2 ≠ 0)
  · rw [← eq]; simpa using pow_lt_pow_left₀ r (norm_nonneg _) (by decide : 2 ≠ 0)
  · rw [← cyo]; exact pow_le_pow_left₀ (by norm_num) k 2
  · rw [← cqo]; exact pow_le_pow_left₀ (by norm_num) z 2

theorem square_of_slit (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) → Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) (b : SlitBounds γ ρ O) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨p,h,i⟩ := through_inward c inj cr pos bd miss (wrap miss) o
  exact b.no_pair h i.1 i.2.1

end SquarePeg.ArcReturn
