import SquarePeg.SupportCut

/-! Reading real chord turns on supporting half-planes. All angles are in turns. -/
namespace SquarePeg.Support
open Set Real AlignedIncidence

private theorem forbidden {x : ℝ} (n : ℤ) (lo : (n : ℝ) + 1/4 < x)
    (hi : x < (n : ℝ) + 3/4) : cos (2*π*x) < 0 := by
  rw [← cos_sub_int_mul_two_pi _ n]
  apply cos_neg_of_pi_div_two_lt_of_lt
  · linarith [mul_lt_mul_of_pos_left lo pi_pos]
  · linarith [mul_lt_mul_of_pos_left hi pi_pos]

variable {X : Type*} [TopologicalSpace X]

private theorem upper_turn {S : Set X} (conn : IsPreconnected S) {f : X → ℝ}
    (cf : ContinuousOn f S) (pos : ∀ x ∈ S, 0 ≤ cos (2*π*f x))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : f b - f a ≤ 1/2 := by
  let n := ⌊f a + 1/4⌋
  have lo : (n : ℝ) ≤ f a + 1/4 := Int.floor_le _
  have hi : f a + 1/4 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  have bound : f a ≤ (n : ℝ) + 1/4 := by
    by_contra! h
    exact not_le.mpr (forbidden n h (by linarith)) (pos a ha)
  by_contra! h
  let c := min (f b) ((n : ℝ) + 1/2)
  have hc : (n : ℝ) + 1/4 < c := lt_min (by linarith) (by linarith)
  obtain ⟨z,hz,ez⟩ := conn.intermediate_value ha hb cf
    (show c ∈ Icc (f a) (f b) from ⟨bound.trans hc.le,min_le_left _ _⟩)
  have hp := pos z hz
  rw [ez] at hp
  exact not_le.mpr (forbidden n hc ((min_le_right _ _).trans_lt (by linarith))) hp

theorem half_turn {S : Set X} (conn : IsPreconnected S) {θ : X → ℝ}
    (ct : ContinuousOn θ S) (A : ℝ) (face : ∀ t ∈ S, 0 ≤ cos (2*π*(θ t-A)))
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : |θ b - θ a| ≤ 1/2 := by
  have c : ContinuousOn (fun t => θ t - A) S := ct.sub continuousOn_const
  have p := upper_turn conn c face ha hb
  have m := upper_turn conn c face hb ha
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A real turn lift for actual nonzero chords on a closed half-plane. -/
theorem chord_half_turn {S : Set X} (conn : IsPreconnected S) {θ : X → ℝ}
    (ct : ContinuousOn θ S) (A : ℝ) (z : X → ℂ)
    (nz : ∀ t ∈ S, z t ≠ 0)
    (lift : ∀ t ∈ S, Circle.exp (2*π*θ t) = bearing (z t))
    (face : ∀ t ∈ S, 0 ≤ (z t / (Circle.exp (2*π*A) : ℂ)).re)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) : |θ b - θ a| ≤ 1/2 := by
  refine half_turn conn ct A ?_ ha hb
  intro t ht
  have h : (‖z t‖ : ℂ) * (Circle.exp (2*π*(θ t-A)) : ℂ) =
      z t / (Circle.exp (2*π*A) : ℂ) := by
    rw [mul_sub, Circle.exp_sub, lift t ht, Circle.coe_div, ← mul_div_assoc]
    exact congrArg (fun w : ℂ => w / (Circle.exp (2*π*A) : ℂ))
      (show (‖z t‖ : ℂ) * (bearing (z t) : ℂ) = z t from Complex.norm_mul_exp_arg_mul_I _)
  have p := face t ht
  rw [← h,Circle.coe_exp, Complex.mul_re, Complex.exp_ofReal_mul_I_re] at p
  have pp : 0 ≤ ‖z t‖ * cos (2*π*(θ t-A)) := by simpa using p
  exact nonneg_of_mul_nonneg_right pp (norm_pos_iff.mpr (nz t ht))

private theorem integer_rigid [PreconnectedSpace X] {f : X → ℝ} (cf : Continuous f)
    (ints : ∀ x, ∃ n : ℤ, f x = n) (a : X) (ha : -1 < f a ∧ f a < 1) :
    ∀ x, f x = 0 := by
  have small (x : X) (h : -1 < f x ∧ f x < 1) : f x = 0 := by
    obtain ⟨n,e⟩ := ints x
    rw [e] at h ⊢
    have h' : (-1 : ℤ) < n ∧ n < 1 := by exact_mod_cast h
    exact_mod_cast (show n = 0 by omega)
  have z := small a ha
  intro x
  apply small
  constructor
  · by_contra! e
    obtain ⟨y,_,hy⟩ := isPreconnected_univ.intermediate_value (mem_univ x)
      (mem_univ a) cf.continuousOn (show (-1/2 : ℝ) ∈ Icc (f x) (f a) from
        ⟨by linarith,by linarith⟩)
    linarith [small y ⟨by linarith,by linarith⟩]
  · by_contra! e
    obtain ⟨y,_,hy⟩ := isPreconnected_univ.intermediate_value (mem_univ a)
      (mem_univ x) cf.continuousOn (show (1/2 : ℝ) ∈ Icc (f a) (f x) from
        ⟨by linarith,by linarith⟩)
    linarith [small y ⟨by linarith,by linarith⟩]

/-- The two support readings need not occur at the same triangle. -/
theorem support_readings [PreconnectedSpace X] {φ γ δ : X → ℝ}
    (cp : Continuous φ) (cg : Continuous γ) (cd : Continuous δ)
    (g : ∀ x, ∃ n : ℤ, γ x - φ x = 1/8 + n)
    (d : ∀ x, ∃ n : ℤ, δ x - φ x = 3/8 + n)
    (b c : X) (hb : |γ b - φ b| ≤ 1/2)
    (hc : |δ c - (φ c + 1/2)| ≤ 1/2) :
    ∀ x, γ x = φ x + 1/8 ∧ δ x = φ x + 3/8 ∧
      (δ x + 1/2) - (γ x + 1/2) - 1/4 = 0 := by
  have eg := integer_rigid ((cg.sub cp).sub (continuous_const (y := (1/8:ℝ))))
    (fun x => by obtain ⟨n,e⟩ := g x; exact ⟨n,by linarith⟩) b
    (by constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2])
  have ed := integer_rigid ((cd.sub cp).sub (continuous_const (y := (3/8:ℝ))))
    (fun x => by obtain ⟨n,e⟩ := d x; exact ⟨n,by linarith⟩) c
    (by constructor <;> linarith [(abs_le.mp hc).1,(abs_le.mp hc).2])
  intro x
  exact ⟨by linarith [eg x], by linarith [ed x], by linarith [eg x,ed x]⟩

/-- On a period-one chord strip, the turn about D on the positive B-to-C
arc cancels the quarter-turn of the closing segment. -/
theorem support_cancellation [PreconnectedSpace X]
    (B C D : X → ℝ) (α : ℝ → ℝ → ℝ)
    (ord : ∀ x, B x < C x ∧ C x < D x ∧ D x < B x + 1)
    (swap : ∀ s t, s < t → t < s + 1 → α t (s+1) = α s t + 1/2)
    (cp : Continuous (fun x => α (B x) (C x)))
    (cg : Continuous (fun x => α (B x) (D x)))
    (cd : Continuous (fun x => α (C x) (D x)))
    (g : ∀ x, ∃ n : ℤ, α (B x) (D x) - α (B x) (C x) = 1/8 + n)
    (d : ∀ x, ∃ n : ℤ, α (C x) (D x) - α (B x) (C x) = 3/8 + n)
    (b c : X) (u v : ℝ)
    (cb : ContinuousOn (α (B b)) (Icc (C b) (D b)))
    (cc : ContinuousOn (α (C c)) (Icc (D c) (B c + 1)))
    (hb : ∀ t ∈ Icc (C b) (D b), 0 ≤ cos (2*π*(α (B b) t-u)))
    (hc : ∀ t ∈ Icc (D c) (B c+1), 0 ≤ cos (2*π*(α (C c) t-v))) :
    ∀ x, α (B x) (D x) = α (B x) (C x) + 1/8 ∧
      α (C x) (D x) = α (B x) (C x) + 3/8 ∧
      α (D x) (C x+1) - α (D x) (B x+1) - 1/4 = 0 := by
  have bnd := half_turn isPreconnected_Icc cb u hb
    (left_mem_Icc.mpr (ord b).2.1.le) (right_mem_Icc.mpr (ord b).2.1.le)
  have cnd := half_turn isPreconnected_Icc cc v hc
    (right_mem_Icc.mpr (ord c).2.2.le) (left_mem_Icc.mpr (ord c).2.2.le)
  rw [swap _ _ (ord c).1 ((ord c).2.1.trans (ord c).2.2)] at cnd
  intro x
  obtain ⟨bc,cd',db⟩ := ord x
  rw [swap _ _ cd' (db.trans (add_lt_add_right bc _)),swap _ _ (bc.trans cd') db]
  exact support_readings cp cg cd g d b c bnd cnd x

end SquarePeg.Support
