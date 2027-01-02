import SquarePeg.RadialComparison

/-!
# Excluding nonzero integer drift and bounding a short tail

A drift estimate can be tested on a background interval of squared radii.
A folded path is allowed to reset its parameter there at a bounded angular
cost. On the inner part we never reset a parameter. The final estimate
has no dependence on the ratio of the largest and smallest step sizes.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Real Set

variable {X : Type*} {S V : Set X} {d F : X → ℝ} {a b : ℝ} {k : ℤ}

theorem Step.neg (h : Step S V d F a b k) :
    Step S V d (fun x => -F x) a b (-k) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,hd,hf⟩ := h.upper x hx
    refine ⟨y,hy,hd,?_⟩
    push_cast
    linarith
  · intro x hx
    obtain ⟨y,hy,hd,hf⟩ := h.lower x hx
    refine ⟨y,hy,hd,?_⟩
    push_cast
    linarith

/-- Every step in a background band can be followed by a return to
the source with the same radius and at most 1.6 radians of phase error. -/
structure Background (S V : Set X) (d F : X → ℝ) (b L U m M : ℝ)
    (N : ℕ) : Prop where
  initial : ∃ x ∈ S, d x = L
  width : 0 ≤ b
  small : b ≤ 0.02
  room : L + N * b ≤ U
  count : M - m < (N : ℝ)
  bound : ∀ x ∈ S, d x ∈ Icc L U → F x ∈ Icc m M
  reset : ∀ y ∈ V, d y ∈ Icc L U → ∃ z ∈ S, d z = d y ∧ |F z - F y| ≤ 1.6

variable {L U m M : ℝ} {N : ℕ}

theorem Background.neg (h : Background S V d F b L U m M N) :
    Background S V d (fun x => -F x) b L U (-M) (-m) N where
  initial := h.initial
  width := h.width
  small := h.small
  room := h.room
  count := by linarith [h.count]
  bound := by
    intro x hx hd
    obtain ⟨hl,hu⟩ := h.bound x hx hd
    exact ⟨neg_le_neg hu,neg_le_neg hl⟩
  reset := by
    intro y hy hd
    obtain ⟨z,hz,he,hf⟩ := h.reset y hy hd
    refine ⟨z,hz,he,?_⟩
    rw [neg_sub_neg,abs_sub_comm]
    exact hf

private theorem drift_nonpos (s : Step S V d F a b k) (ha : 0 ≤ a)
    (h : Background S V d F b L U m M N) : k ≤ 0 := by
  by_contra! hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k)
  have hp : 3 < (k : ℝ)*π :=
    pi_gt_three.trans_le (by simpa using mul_le_mul_of_nonneg_right hk' pi_pos.le)
  have hroom (i : ℕ) (hi : i ≤ N) : L + i*b ≤ U := by
    have hc : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hi
    linarith [mul_le_mul_of_nonneg_right hc h.width, h.room]
  have climb (i : ℕ) (hi : i ≤ N) :
      ∃ x ∈ S, d x ∈ Icc L (L + i*b) ∧ m + i ≤ F x := by
    induction i with
    | zero =>
      obtain ⟨x,hx,hd⟩ := h.initial
      have hl := (h.bound x hx ⟨hd.ge,by simpa [hd] using hroom 0 hi⟩).1
      exact ⟨x,hx,by simp [hd],by simpa using hl⟩
    | succ i ih =>
      obtain ⟨x,hx,⟨hl,hu⟩,hf⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨y,hy,⟨ha',hb'⟩,hf'⟩ := s.lower x hx
      have hy' : d y ≤ L + (↑(i+1 : ℕ) : ℝ)*b := by push_cast; linarith
      obtain ⟨z,hz,he,hf''⟩ := h.reset y hy
        ⟨by linarith, hy'.trans (hroom (i+1) hi)⟩
      refine ⟨z,hz,⟨by linarith,he.le.trans hy'⟩,?_⟩
      push_cast
      linarith [(abs_le.mp hf'').1, h.small]
  obtain ⟨x,hx,⟨hl,hu⟩,hf⟩ := climb N le_rfl
  linarith [h.count,(h.bound x hx ⟨hl,hu.trans h.room⟩).2]

/-- An integer translates both angular estimates. If nonzero, one
choice of sign forces a full radian of progress per background step. -/
theorem Step.drift_zero (s : Step S V d F a b k) (ha : 0 ≤ a)
    (h : Background S V d F b L U m M N) : k = 0 := by
  have h₁ := drift_nonpos s ha h
  have h₂ := drift_nonpos s.neg ha h.neg
  omega

/-- A positive step with zero drift may cost twice its own displacement.
Iteration does not replace this local error by the worst step size. -/
theorem tail_upper {D : Set X} {t : ℝ} (ha : 0 < a)
    (ht : ∀ x ∈ D, t ≤ d x → F x ≤ M)
    (hs : ∀ x ∈ D, d x < t →
      ∃ y ∈ D, d y - d x ∈ Icc a b ∧ -2 * (d y - d x) ≤ F y - F x)
    {x : X} (hx : x ∈ D) (hx' : d x ≤ t+b) : F x ≤ M + 2*(t+b-d x) := by
  have reach (n : ℕ) (z : X) (hz : z ∈ D) (hu : d z ≤ t+b)
      (hn : t ≤ d z + n*a) : F z ≤ M + 2*(t+b-d z) := by
    induction n generalizing z with
    | zero =>
      have he : t ≤ d z := by simpa using hn
      linarith [ht z hz he]
    | succ n ih =>
      rcases le_or_gt t (d z) with he|he
      · linarith [ht z hz he]
      obtain ⟨y,hy,⟨hl,hb⟩,hf⟩ := hs z hz he
      push_cast at hn
      have h := ih y hy (by linarith) (by linarith)
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((t-d x)/a)
  exact reach n x hx hx' (by linarith [(div_lt_iff₀ ha).mp hn])

/-- Each short step can use a different choice of the two components,
different intermediate path, or different background test. -/
theorem tail_bounds {D : Set X} {t : ℝ} (ha : 0 < a)
    (ht : ∀ x ∈ D, t ≤ d x → F x ∈ Icc m M)
    (hs : ∀ x ∈ D, d x < t →
      ∃ S V : Set X, ∃ k : ℤ, ∃ L U m' M' : ℝ, ∃ N : ℕ,
        x ∈ S ∧ V ⊆ D ∧ Step S V d F a b k ∧ Background S V d F b L U m' M' N)
    {x : X} (hx : x ∈ D) (hx' : d x ≤ t+b) :
    F x ∈ Icc (m-2*(t+b-d x)) (M+2*(t+b-d x)) := by
  have jump (z : X) (hz : z ∈ D) (hl : d z < t) :
      ∃ S V : Set X, z ∈ S ∧ V ⊆ D ∧ Step S V d F a b 0 := by
    obtain ⟨A,B,i,_,_,_,_,_,hi,hv,s,h⟩ := hs z hz hl
    rw [s.drift_zero ha.le h] at s
    exact ⟨A,B,hi,hv,s⟩
  constructor
  · have h : -F x ≤ -m + 2*(t+b-d x) := by
      apply tail_upper (F := fun z => -F z) ha
        (fun z hz h => neg_le_neg (ht z hz h).1) _ hx hx'
      intro z hz hl
      obtain ⟨A,B,hi,hv,s⟩ := jump z hz hl
      obtain ⟨y,hy,hr,hf⟩ := s.upper z hi
      refine ⟨y,hv hy,hr,?_⟩
      push_cast at hf
      dsimp
      linarith
    linarith
  · apply tail_upper ha (fun z hz h => (ht z hz h).2) _ hx hx'
    intro z hz hl
    obtain ⟨A,B,hi,hv,s⟩ := jump z hz hl
    obtain ⟨y,hy,hr,hf⟩ := s.lower z hi
    refine ⟨y,hv hy,hr,?_⟩
    push_cast at hf
    linarith

end SquarePeg.RadialPhase
