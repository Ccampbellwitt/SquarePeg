import SquarePeg.RadialWalk

/-!
# A finite family of folded passages

Each component offers its own integer drift. A short comparison on a
part of the path with bounded angular range tests a walk's cumulative
drift. Repetition and deletion of cycles then bound an arbitrarily long
chain of low parameters before it reaches the outer region.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Real Set

variable {I X : Type*} {A : I → Set X} {D : Set X} {d F : X → ℝ} {a b : ℝ}
    {i j : I} {k : ℤ} {n : ℕ}

/-- We only ask for the target parameter to lie in the next component
when its radius does not overshoot the background interval. -/
def Link (A : I → Set X) (D : Set X) (d F : X → ℝ) (a b : ℝ)
    (i j : I) (k : ℤ) : Prop :=
  (∃ x ∈ A i, d x = 1.12) ∧
    ∃ V : Set X, V ⊆ D ∧ (∀ y ∈ V, d y ≤ 1.2 → y ∈ A j) ∧ Step (A i) V d F a b k

theorem Link.neg (h : Link A D d F a b i j k) :
    Link A D d (fun x => -F x) a b i j (-k) := by
  obtain ⟨hi,V,hv,ht,h⟩ := h
  exact ⟨hi,V,hv,ht,h.neg⟩

theorem Walk.reflect (h : Walk (Link A D d F a b) i j n k) :
    Walk (Link A D d (fun x => -F x) a b) i j n (-k) := by
  induction h with
  | nil => rw [neg_zero]; exact .nil _
  | cons e _ ih =>
    rw [neg_add]
    exact .cons e.neg ih

/-- An upper comparison through a prescribed walk. -/
theorem Walk.shadow (h : Walk (Link A D d F a b) i j n k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {x : X} (hx : x ∈ A i) (hr : d x + n*b ≤ 1.2) :
    ∃ y ∈ A j, d x ≤ d y ∧ d y ≤ d x + n*b ∧
      F y - F x ≤ (k : ℝ) * π + 2*(d y - d x) := by
  induction h generalizing x with
  | nil => exact ⟨x,hx,le_rfl,by simp,by simp⟩
  | @cons i j l k h n e _ ih =>
    obtain ⟨-,V,-,ht,s⟩ := e
    obtain ⟨y,hy,⟨hl,hu⟩,hf⟩ := s.upper x hx
    push_cast at hr
    have hy' : d y + n*b ≤ 1.2 := by linarith
    have hy'' := ht y hy (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb])
    obtain ⟨z,hz,h₁,h₂,h₃⟩ := ih hy'' hy'
    refine ⟨z,hz,by linarith,?_,?_⟩ <;> push_cast <;> linarith

/-- Data required for comparisons on the outer part of the path. -/
structure Test (A : I → Set X) (D : Set X) (d F : X → ℝ) (a b m M : ℝ) : Prop where
  pos : 0 < a
  width : 0 ≤ b
  small : b ≤ 0.002
  order : m ≤ M
  inside : ∀ i, A i ⊆ D
  bound : ∀ x ∈ D, 1.01 ≤ d x → F x ∈ Icc m M
  move : ∀ i, (∃ x ∈ A i, d x < 1.01) → ∃ j k, Link A D d F a b i j k

variable {m M : ℝ}

theorem Test.neg (h : Test A D d F a b m M) :
    Test A D d (fun x => -F x) a b (-M) (-m) where
  pos := h.pos
  width := h.width
  small := h.small
  order := neg_le_neg h.order
  inside := h.inside
  bound := by
    intro x hx hd
    obtain ⟨hl,hu⟩ := h.bound x hx hd
    exact ⟨neg_le_neg hu,neg_le_neg hl⟩
  move := by
    intro i hi
    obtain ⟨j,k,e⟩ := h.move i hi
    exact ⟨j,-k,e.neg⟩

private theorem short_lower (h : Test A D d F a b m M)
    (u : Walk (Link A D d F a b) i j n k) (hn : (n : ℝ)*b ≤ 0.08) :
    m-M-0.16 ≤ (k : ℝ)*π := by
  have hi : n = 0 ∧ k = 0 ∨ (∃ x ∈ A i, d x = 1.12) := by
    cases u with
    | nil => exact .inl ⟨rfl,rfl⟩
    | cons e _ => exact .inr e.1
  rcases hi with ⟨_,hk⟩|⟨x,hx,hd⟩
  · rw [hk,Int.cast_zero]
    linarith [h.order]
  obtain ⟨y,hy,hl,hu,hf⟩ := u.shadow h.pos.le h.width hx (by linarith)
  have h₁ := (h.bound x (h.inside i hx) (by linarith)).2
  have h₂ := (h.bound y (h.inside j hy) (by linarith)).1
  linarith

theorem Test.short_bound (h : Test A D d F a b m M)
    (u : Walk (Link A D d F a b) i j n k) (hn : (n : ℝ)*b ≤ 0.08) :
    |(k : ℝ)*π| ≤ M-m+0.16 := by
  have h₁ := short_lower h u hn
  have h₂ := short_lower h.neg u.reflect hn
  push_cast at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩


/-- The lower estimates define at least one finite walk to the outer
part. The number of steps may greatly exceed the number of components. -/
theorem Test.escape (h : Test A D d F a b m M) {x : X} (hx : x ∈ A i)
    (hd : d x < 1.01) :
    ∃ j n k, Walk (Link A D d F a b) i j n k ∧
      F x + (k : ℝ)*π ≤ M + 2*(1.01+b-d x) := by
  have reach (s : ℕ) (l : I) (z : X) (hz : z ∈ A l)
      (hu : d z ≤ 1.01+b) (hs : 1.01 ≤ d z + s*a) :
      ∃ j n k, Walk (Link A D d F a b) l j n k ∧
        F z + (k : ℝ)*π ≤ M + 2*(1.01+b-d z) := by
    induction s generalizing l z with
    | zero =>
      have hd' : 1.01 ≤ d z := by simpa using hs
      refine ⟨l,0,0,.nil _,?_⟩
      push_cast
      linarith [(h.bound z (h.inside l hz) hd').2]
    | succ s ih =>
      rcases le_or_gt 1.01 (d z) with hd'|hd'
      · refine ⟨l,0,0,.nil _,?_⟩
        push_cast
        linarith [(h.bound z (h.inside l hz) hd').2]
      obtain ⟨t,k,e⟩ := h.move l ⟨z,hz,hd'⟩
      obtain ⟨V,_,hc,st⟩ := e.2
      obtain ⟨y,hy,⟨hl,hb⟩,hf⟩ := st.lower z hz
      have hy' := hc y hy (by linarith [h.small])
      push_cast at hs
      obtain ⟨j,n,p,u,hp⟩ := ih t y hy' (by linarith) (by linarith)
      refine ⟨j,n+1,k+p,.cons e u,?_⟩
      push_cast
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((1.01-d x)/a)
  exact reach n i x hx (by linarith [h.width]) (by linarith [(div_lt_iff₀ h.pos).mp hn])

variable [Fintype I] {N : ℕ}

theorem Test.walk_bound (h : Test A D d F a b m M) (hc : M-m+0.16 < (N : ℝ))
    (hr : (↑(N * Fintype.card I) : ℝ)*b ≤ 0.08)
    (u : Walk (Link A D d F a b) i j n k) :
    |(k : ℝ)*π| ≤ M-m+0.16 := by
  have hn : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith [h.order]
    exact_mod_cast this
  refine Walk.bound_of_short hc hn ?_ u
  intro x y r s w hw
  exact h.short_bound w ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) h.width).trans hr)

theorem Test.upper (h : Test A D d F a b m M) (hc : M-m+0.16 < (N : ℝ))
    (hr : (↑(N * Fintype.card I) : ℝ)*b ≤ 0.08)
    {x : X} (hx : x ∈ A i) (hd : d x ∈ Ico 0.99 1.01) :
    F x ≤ M + (M-m) + 0.21 := by
  obtain ⟨j,n,k,u,hk⟩ := h.escape hx hd.2
  have hv := (abs_le.mp (h.walk_bound hc hr u)).1
  linarith [h.small,hd.1]

/-- The graph accounts for all visits, even when different parameters
of the path have exactly the same squared radius. -/
theorem Test.oscillation (h : Test A D d F a b m M) (hc : M-m+0.16 < (N : ℝ))
    (hr : (↑(N * Fintype.card I) : ℝ)*b ≤ 0.08)
    (cover : ∀ x ∈ D, d x < 1.01 → 0.99 ≤ d x ∧ ∃ i, x ∈ A i)
    {x y : X} (hx : x ∈ D) (hy : y ∈ D) :
    |F x - F y| ≤ 3*(M-m) + 0.42 := by
  have bound (z : X) (hz : z ∈ D) :
      F z ∈ Icc (m-(M-m)-0.21) (M+(M-m)+0.21) := by
    rcases le_or_gt 1.01 (d z) with hd|hd
    · obtain ⟨hl,hu⟩ := h.bound z hz hd
      exact ⟨by linarith,by linarith⟩
    obtain ⟨hl,i,hi⟩ := cover z hz hd
    have hf := h.neg.upper (N := N) (by linarith) hr hi ⟨hl,hd⟩
    exact ⟨by linarith, h.upper hc hr hi ⟨hl,hd⟩⟩
  obtain ⟨hx₁,hx₂⟩ := bound x hx
  obtain ⟨hy₁,hy₂⟩ := bound y hy
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end SquarePeg.RadialPhase
