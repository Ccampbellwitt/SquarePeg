import SquarePeg.WeightedExcursion
import SquarePeg.CenterRays

/-! Opposite colors at a common acute vertex, and the intervening
right vertex. Throughout, X is an actual mark or its predicted
position in one fixed plane. -/

noncomputable section
namespace SquarePeg.AcutePin
open Set LocalDegree WeightedExcursion Exchange
open Complex (I)

variable {G : Set ℂ} {B X Y O : ℂ} {t : ℝ}

/-- With A = X, the predicted D and C, in positive square order ABCD. -/
def dia (B X : ℂ) : ℂ := B + (1-I)*(X-B)
def adj (B X : ℂ) : ℂ := B - I*(X-B)
def midpoint (B Y : ℂ) : ℂ := B + (1+I)*(Y-B)/2
def other (B Y : ℂ) : ℂ := B + (1-I)*(Y-B)/2

theorem dia_eq : dia B X = X + I*(B-X) := by unfold dia; ring
theorem adj_eq : adj B X = B + I*(B-X) := by unfold adj; ring

theorem dia_midpoint (B Y : ℂ) : dia B (midpoint B Y) = Y := by
  unfold dia midpoint
  linear_combination -(Y-B)/2 * Complex.I_sq

theorem midpoint_dia (B X : ℂ) : midpoint B (dia B X) = X := by
  unfold dia midpoint
  linear_combination -(X-B)/2 * Complex.I_sq

theorem adj_midpoint (B Y : ℂ) : adj B (midpoint B Y) = other B Y := by
  unfold adj midpoint other
  linear_combination -(Y-B)/2 * Complex.I_sq

theorem side_ratio (B X : ℂ) : ‖dia B X-B‖^2 = 2*‖X-B‖^2 := by
  unfold dia
  rw [add_sub_cancel_left,norm_mul,mul_pow,Complex.sq_norm]
  have h : Complex.normSq (1-I) = 2 := by norm_num [Complex.normSq_apply]
  rw [h]

theorem square (b : B ∈ G) (x : X ∈ G) (d : dia B X ∈ G)
    (c : adj B X ∈ G) (ne : X ≠ B) : HasCenteredSquare G := by
  have nd : B - dia B X ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    apply ne
    calc
      X = midpoint B (dia B X) := (midpoint_dia _ _).symm
      _ = midpoint B B := congrArg (midpoint B) h.symm
      _ = B := by simp [midpoint]
  apply square_of_centered_diagonals d x b c nd
  · unfold adj dia
    linear_combination -(X-B)*Complex.I_sq
  unfold adj dia
  ring

/-- On a fixed full diagonal even an unordered pair of opposite
strict readings would be impossible. -/
theorem same_diagonal {Z : ℂ} (h : dia B X = dia B Z) : X = Z := by
  simpa only [midpoint_dia] using congrArg (midpoint B) h

/-- The straight comparison from the diagonal switch to the interior mark. -/
def strip (B O : ℂ) (t : ℝ) := midpoint B (B+(1-I*t)*(O-B))

theorem strip_zero : strip B O 0 = midpoint B O := by simp [strip]
theorem strip_one : strip B O 1 = O := by
  simpa only [strip,dia,Complex.ofReal_one,mul_one] using midpoint_dia B O

theorem strip_dia (B O : ℂ) (t : ℝ) :
    dia B (strip B O t) = O + I*t*(B-O) := by
  rw [strip,dia_midpoint]
  ring

theorem strip_affine (B O : ℂ) (t : ℝ) :
    strip B O t - O = (1-t : ℂ)*(midpoint B O-O) := by
  unfold strip midpoint
  linear_combination -(t : ℂ)*(O-B)/2 * Complex.I_sq

theorem middle_bound (B O : ℂ) :
    2*‖midpoint B O-O‖^2 = ‖B-O‖^2 := by
  have eq : 2*(midpoint B O-O)=(1-I)*(B-O) := by unfold midpoint; ring
  have h := side_ratio O B
  rw [dia,add_sub_cancel_left,← eq,norm_mul,Complex.norm_ofNat] at h
  linarith

theorem strict_strip (ne : B ≠ O) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖strip B O t-O‖ < ‖B-O‖ := by
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have c : ‖midpoint B O-O‖ < ‖B-O‖ := by nlinarith [middle_bound B O]
  rw [strip_affine,norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt c

theorem strict_dia (ne : B ≠ O) (ht : t ∈ Ico (0:ℝ) 1) :
    ‖dia B (strip B O t)-O‖ < ‖B-O‖ := by
  rw [strip_dia,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) ht.2

theorem strip_frame (B O : ℂ) (t : ℝ) :
    strip B O t = O + ((1-t)*(1-I)/2)*(B-O) ∧
    adj B (strip B O t) = O + ((1+t)*(1+I)/2)*(B-O) := by
  have h := strip_affine B O t
  have e : strip B O t = O + ((1-t)*(1-I)/2)*(B-O) := by
    unfold midpoint at h
    linear_combination h
  refine ⟨e,?_⟩
  rw [e]
  unfold adj
  linear_combination (1-(t:ℂ))*(B-O)/2*Complex.I_sq

theorem slot {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (h : CenterRays.X a b c + CenterRays.Y a c d = 0) :
    d/b ∈ Ioo (0:ℝ) 1 ∧ CenterRays.k*a=b-d ∧
    CenterRays.Y a c d = c-(b+d)/CenterRays.k := by
  have eq := (CenterRays.radial_change a b c d).1
  rw [h] at eq
  have sum := (mul_eq_zero.mp eq.symm).resolve_left CenterRays.k_pos.ne'
  have ak : CenterRays.k*a=b-d := by linarith
  refine ⟨⟨div_pos hd hb,(div_lt_one hb).mpr (by linarith [mul_pos CenterRays.k_pos ha])⟩,
    ak,?_⟩
  unfold CenterRays.Y
  have e : (b+d)/CenterRays.k = a+CenterRays.k*d := by
    apply (div_eq_iff CenterRays.k_pos.ne').mpr
    linear_combination -ak - d*CenterRays.kk
  rw [e]
  ring

variable {a b : ℝ} {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {w : ℝ → ℤ}

/-- Square exclusion supplies the clearance of the other color
at every noncollapsed diagonal contact. -/
theorem clear (miss : ¬ HasCenteredSquare G) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (hb : B ∈ G) (hx : X ∈ G) (ne : X ≠ B) (d : ρ (dia B X) = 0) :
    ρ (adj B X) ≠ 0 :=
  fun c => miss (square hb hx ((zero _).mp d) ((zero _).mp c) ne)

/-- All three true triangles on the same weighted excursion.
The two acute tests have opposite colors and necessarily different
second acute marks. The right test uses an intermediate parameter. -/
theorem three (hb : B ∈ G) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (arc : ∀ s ∈ Ioo a b, γ s ∈ G ∧ γ s ≠ B)
    (T : Test (fun s => ρ (dia B (γ s))) (fun s => ρ (adj B (γ s))) w a b) :
    ∃ p r q, B ∈ G ∧ a < p ∧ p < r ∧ r < q ∧ q < b ∧
      dia B (γ p) ∈ G ∧ dia B (γ q) ∈ G ∧ dia B (γ p) ≠ dia B (γ q) ∧
      Opp (ρ (adj B (γ p))) (ρ (adj B (γ q))) ∧ adj B (γ r) ∈ G ∧
      ρ (dia B (γ r)) < 0 ∧ w p ≠ 0 ∧
      (∀ t ∈ Ioo p q, ρ (dia B (γ t)) < 0) ∧
      ∀ t ∈ Icc p q, γ t ∈ G ∧ γ t ≠ B ∧ w t = w p := by
  obtain ⟨p,r,q,ap,pr,rq,qb,hp,hq,op,gr,fr,neg,nw,same⟩ := linked T
  refine ⟨p,r,q,hb,ap,pr,rq,qb,(zero _).mp hp,(zero _).mp hq,?_,op,
    (zero _).mp gr,fr,nw,neg,?_⟩
  · intro h
    rw [same_diagonal h] at op
    rcases op with h|h <;> exact (lt_asymm h.1 h.2)
  intro t ht
  have m := arc _ ⟨ap.trans_le ht.1,ht.2.trans_lt qb⟩
  exact ⟨m.1,m.2,same _ ht⟩

/-- Recover the weighted test for a genuine closed parametrization
on the square-free branch. Its degree is an explicit input. -/
def build (miss : ¬ HasCenteredSquare G) (zero : ∀ z, ρ z = 0 ↔ z ∈ G)
    (cr : Continuous ρ) (cg : Continuous γ)
    (hb : B ∈ G) (ab : a ≤ b) (left : γ a = B) (right : γ b = B)
    (arc : ∀ s ∈ Ioo a b, γ s ∈ G ∧ γ s ≠ B)
    (wa : w a = 0) (wb : w b = 0)
    (cw : ContinuousOn w (Icc a b ∩ {s | ρ (dia B (γ s)) ≤ 0}))
    (P : Potential (fun s => ρ (dia B (γ s))))
    (read : ∀ s ∈ Icc a b, ρ (dia B (γ s)) = 0 →
      P.neg s - P.pos s = if ρ (adj B (γ s)) < 0 then w s else 0)
    (idx : P.index a b ≠ 0) :
    Test (fun s => ρ (dia B (γ s))) (fun s => ρ (adj B (γ s))) w a b where
  ca := by unfold dia; fun_prop
  cb := by unfold adj; fun_prop
  weight := cw
  order := ab
  left := by simp only [left,dia,sub_self,mul_zero,add_zero]; exact (zero B).mpr hb
  right := by simp only [right,dia,sub_self,mul_zero,add_zero]; exact (zero B).mpr hb
  wa := wa
  wb := wb
  clear := fun s h => clear miss zero hb (arc s h).1 (arc s h).2
  P := P
  read := read
  charge := idx

/-- The other interval is traversed with C real. On it both
other predictions are exterior, and their signed distances agree
somewhere strictly between the two distinct contact types. -/
def fromC (B C : ℂ) := B+I*(C-B)
def fourth (B C : ℂ) := B+(1+I)*(C-B)

theorem fromC_identity (B C : ℂ) :
    adj B (fromC B C) = C ∧ dia B (fromC B C) = fourth B C := by
  unfold adj dia fromC fourth
  constructor <;> linear_combination -(C-B)*Complex.I_sq

theorem linked_arc {u v : ℝ → ℝ}
    (zero : ∀ z, ρ z = 0 ↔ z ∈ G) (hb : B ∈ G)
    (arc : ∀ s ∈ Ioo a b, γ s ∈ G ∧ γ s ≠ B)
    (hu : ∀ s, u s = ρ (fromC B (γ s))) (hv : ∀ s, v s = ρ (fourth B (γ s)))
    (T : Test (fun x => max (u x) (v x)) (fun x => v x - u x) w a b) :
    ∃ p r q, a < p ∧ p < r ∧ r < q ∧ q < b ∧ B ∈ G ∧
      ((fromC B (γ p) ∈ G ∧ v p < 0 ∧ fourth B (γ q) ∈ G ∧ u q < 0) ∨
       (fourth B (γ p) ∈ G ∧ u p < 0 ∧ fromC B (γ q) ∈ G ∧ v q < 0)) ∧
      u r = v r ∧ u r < 0 ∧ (∀ t ∈ Ioo p q, u t < 0 ∧ v t < 0) ∧
      w p ≠ 0 ∧ ∀ t ∈ Icc p q, γ t ∈ G ∧ γ t ≠ B ∧ w t = w p := by
  obtain ⟨p,r,q,ap,pr,rq,qb,e,eq,lt,neg,nw,same⟩ := joint T
  refine ⟨p,r,q,ap,pr,rq,qb,hb,?_,eq,lt,neg,nw,?_⟩
  · simpa only [hu,hv,zero] using e
  intro t ht
  have m := arc _ ⟨ap.trans_le ht.1,ht.2.trans_lt qb⟩
  exact ⟨m.1,m.2,same _ ht⟩


end SquarePeg.AcutePin
end
