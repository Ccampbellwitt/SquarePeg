import SquarePeg.SlantedSelection

/-! Quantitative excursion forced by a simultaneous interior reading. -/
noncomputable section
namespace SquarePeg.Slanted
open Set Support Exchange RelativePhase
open scoped unitInterval
variable {k : ℝ} {γ : Circle → ℂ} {ρ : ℂ → ℝ} {p : Position}

/-- Tangential allowance per unit inward depth. -/
def cost (k : ℝ) := if k < 0 then 1 - k + k^2 else max 0 (1-k)

/-- p is the horizontal support span, v the depth of the moving point,
d its height deficit from the anchor and h its deficit from a gap end. -/
theorem excursion_bound {p v d h : ℝ} (pp : 0 < p) (a : k*(p-v) ≤ d)
    (b : d < p) (c : d < v) (e : p-v+k*d < 0) (j : h ≤ d-k*p) :
    h < cost k * v ∧ (0 ≤ k → p < v) ∧ p < (1 + max 0 (-k))*v := by
  unfold cost
  split_ifs with hk
  · have z := mul_lt_mul_of_neg_left c hk
    have m : p < (1-k)*v := by linarith
    refine ⟨?_,fun kn => False.elim (not_le_of_gt hk kn),?_⟩
    · linarith [mul_lt_mul_of_neg_left m hk]
    · rw [max_eq_right (neg_nonneg.mpr hk.le)]
      linarith
  · have hn := le_of_not_gt hk
    have m : p < v := by
      apply lt_of_not_ge
      intro bad
      have q := (mul_nonneg hn (sub_nonneg.mpr bad)).trans a
      linarith [mul_nonneg hn q]
    refine ⟨?_,fun _ => m,?_⟩
    · have u := mul_le_mul_of_nonneg_right (le_max_right 0 (1-k)) pp.le
      have w := mul_le_mul_of_nonneg_left m.le (le_max_left 0 (1-k))
      linarith
    · rw [max_eq_left (neg_nonpos.mpr hn)]
      linarith

/-- When B moves, swap the two marks and reverse orientation. These
coordinates differ from orthonormal coordinates by a common scale. -/
def reflectedX (k : ℝ) (n : Circle) (z : ℂ) := k * depth n z + Y n z
def reflectedY (k : ℝ) (n : Circle) (z : ℂ) := depth n z - k * Y n z

theorem other_width (sep : Separate k γ) (hp : p ∈ pairs k γ) :
    reflectedX k p.1 (γ p.2.2) < reflectedX k p.1 (γ p.2.1) := by
  have m := (hp p.2.2).1
  have h : back k p.1 (γ p.2.1) < back k p.1 (γ p.2.2) := by
    apply m.lt_of_ne
    intro e
    apply sep (p.1,p.2.2,p.2.2) _ rfl
    exact fun v => ⟨e.ge.trans (hp v).1,(hp v).2⟩
  exact lt_of_neg_lt_neg h

def Beyond (k : ℝ) (X Y : ℂ → ℝ) (V O A : ℂ) : Prop :=
  Y V - Y A < cost k * (X V - X A) ∧
  (0 ≤ k → X A < X O) ∧ X V - X O < (1 + max 0 (-k)) * (X V - X A)

private theorem back_eq (k : ℝ) (n : Circle) (z : ℂ) :
    back k n z = -(k * depth n z + Y n z) := rfl

theorem moving_U (sep : Separate k γ) (d : Defining γ ρ) (hp : p ∈ pairs k γ)
    (u : Circle) (hit : BothInside γ ρ (p.1,p.2.1,u)) :
    Beyond k (depth p.1) (Y p.1) (γ p.2.2) (γ p.2.1) (γ u) := by
  obtain ⟨l,r⟩ := strict_bounds d hp (z := first (γ p.2.1) (γ u)) hit.1
  have m := (strict_bounds d hp (z := second (γ p.2.1) (γ u)) hit.2).2
  have j := (hp p.2.2).1
  have a := (hp u).1
  simp only [back_eq] at l j a
  obtain ⟨p1,p2,q1,_⟩ := coords p.1 (γ p.2.1) (γ u)
  rw [p1,p2] at l
  rw [p1] at r
  rw [q1] at m
  have b := excursion_bound (k := k) (v := depth p.1 (γ p.2.2) - depth p.1 (γ u))
    (d := Y p.1 (γ p.2.1) - Y p.1 (γ u)) (h := Y p.1 (γ p.2.2) - Y p.1 (γ u))
    (sub_pos.mpr (width sep hp)) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  exact ⟨b.1,fun hk => by linarith [b.2.1 hk],b.2.2⟩

theorem moving_B (sep : Separate k γ) (d : Defining γ ρ) (hp : p ∈ pairs k γ)
    (u : Circle) (hit : BothInside γ ρ (p.1,u,p.2.2)) :
    Beyond k (reflectedX k p.1) (reflectedY k p.1) (γ p.2.1) (γ p.2.2) (γ u) := by
  obtain ⟨l,_⟩ := strict_bounds d hp (z := first (γ u) (γ p.2.2)) hit.1
  obtain ⟨m,r⟩ := strict_bounds d hp (z := second (γ u) (γ p.2.2)) hit.2
  simp only [back_eq] at l m
  obtain ⟨p1,p2,q1,q2⟩ := coords p.1 (γ u) (γ p.2.2)
  rw [p1,p2] at l
  rw [q1,q2] at m
  rw [q1] at r
  have w : 0 < 1+k^2 := by positivity
  have h := sub_pos.mpr (other_width sep hp)
  unfold reflectedX at h
  let X := reflectedX k p.1
  let Z := reflectedY k p.1
  have a := mul_nonneg w.le (sub_nonneg.mpr (hp u).2)
  have c := mul_nonneg w.le (sub_nonneg.mpr (hp p.2.1).2)
  have e := mul_lt_mul_of_pos_left r w
  have b := excursion_bound (k := k) (v := X (γ p.2.1) - X (γ u))
    (d := Z (γ p.2.2) - Z (γ u)) (h := Z (γ p.2.1) - Z (γ u)) h
    (by unfold X Z reflectedX reflectedY; linarith only [a])
    (by unfold Z reflectedY; linarith only [m])
    (by unfold X Z reflectedX reflectedY; linarith only [l])
    (by unfold X Z reflectedX reflectedY; linarith only [e])
    (by unfold Z reflectedY; linarith only [c])
  refine ⟨b.1,fun hk => ?_,b.2.2⟩
  have z := b.2.1 hk
  unfold X reflectedX at z
  unfold reflectedX
  linarith only [z]

/-- Only actual marks and their support coordinates enter this test. -/
def Past (k : ℝ) (γ : Circle → ℂ) (p q : Position) : Prop :=
  (q.2.1 = p.2.1 ∧ Beyond k (depth p.1) (Y p.1) (γ p.2.2) (γ p.2.1) (γ q.2.2)) ∨
  (q.2.2 = p.2.2 ∧ Beyond k (reflectedX k p.1) (reflectedY k p.1)
      (γ p.2.1) (γ p.2.2) (γ q.2.1))

theorem Motion.past {f : I → Position} (m : Motion k γ f) (sep : Separate k γ)
    (d : Defining γ ρ) {s t : I} (hp : f s ∈ pairs k γ) (hit : BothInside γ ρ (f t)) :
    Past k γ (f s) (f t) := by
  have hn := (m.2.2.2.1 t).trans (m.2.2.2.1 s).symm
  rcases m.2.2.2.2 with a|b
  · have e := (a t).trans (a s).symm
    have eq : f t = ((f s).1,(f s).2.1,(f t).2.2) := Prod.ext hn (Prod.ext e rfl)
    exact .inl ⟨e,moving_U sep d hp _ (eq ▸ hit)⟩
  · have e := (b t).trans (b s).symm
    have eq : f t = ((f s).1,(f t).2.1,(f s).2.2) := Prod.ext hn (Prod.ext rfl e)
    exact .inr ⟨e,moving_B sep d hp _ (eq ▸ hit)⟩

/-- One and the same interior mark violates the bounds at both ends. -/
theorem forced_excursion (sep : Separate k γ) (d : Defining γ ρ) (hγ : Continuous γ)
    (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ (f : I → Position) (x y : I), Gap k γ f x y ∧
      Changes (readPhase (phase γ ρ) ∘ f) x y ∧ InsideRoles γ ρ f x y ∧
      ∃ t ∈ Ioo x y, BothInside γ ρ (f t) ∧
        Past k γ (f x) (f t) ∧ Past k γ (f y) (f t) := by
  obtain ⟨f,x,y,g,c,r,t,ht,h⟩ := selection sep d hγ inj miss ess
  exact ⟨f,x,y,g,c,r,t,ht,h,g.motion.past sep d g.left h,g.motion.past sep d g.right h⟩

/-- A purely geometric exclusion on gaps suffices with the winding input.
This does not request any chosen arc, initial jump or terminal height. -/
theorem square_of_confined (sep : Separate k γ) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ)
    (wind : ¬ HasCenteredSquare (range γ) → Essential ∅ (halfTest (phase γ ρ)))
    (confined : ∀ (f : I → Position) (x y : I), Gap k γ f x y → ∀ t ∈ Ioo x y,
      ¬ (Past k γ (f x) (f t) ∧ Past k γ (f y) (f t))) :
    HasCenteredSquare (range γ) := by
  by_contra no
  obtain ⟨f,x,y,g,_,_,t,ht,_,h⟩ := forced_excursion sep d hγ inj no (wind no)
  exact confined f x y g t ht h

end SquarePeg.Slanted
