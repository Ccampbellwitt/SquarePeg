import SquarePeg.NestedTransport

/-! # Height transfer for a marked member of a nested triple

The lift construction, degree evaluation on fibres and interval enumeration
are inputs. The two compact spaces in the transfer theorem may differ.
-/

namespace SquarePeg.MarkedHeight
open Set

theorem same_degree_at_equality {T : Type*} (d : T → ℤ) {a b c : T}
    (h : d a = 1) (k : d b = 0) (l : d c = 1) :
    a ≠ b ∧ b ≠ c := by
  constructor
  · intro e
    rw [e, k] at h
    contradiction
  · intro e
    rw [e, l] at k
    contradiction

theorem rotated_chords {A B X Y C : ℂ}
    (h : C-A = Complex.I*(B-A)) (k : C-X = Complex.I*(Y-X)) :
    B-Y = -(1+Complex.I)*(X-A) := by
  have aux : Complex.I*(B-Y + (1+Complex.I)*(X-A)) = 0 := by
    linear_combination k - h + (X-A)*Complex.I_sq
  have z := (mul_eq_zero.mp aux).resolve_left Complex.I_ne_zero
  linear_combination z

theorem seed_sheet {s t : ℝ} {j : ℤ}
    (seed : 138 < s ∧ s < 188) (bound : s-180 < t ∧ t < s+180)
    (res : t = 225 + 360*j) : t = 225 := by
  rcases lt_trichotomy j 0 with h|h|h
  · have a : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith
  · simp [h] at res
    exact res
  · have a : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith

theorem outer_derivative {m s a b : ℝ}
    (lo : 0 ≤ m) (hi : m ≤ 1) (p : 0 < b) (h : a-b < s) :
    0 < (1+m)*b + (1-m)*(s-a) := by
  by_cases h0 : m = 1
  · subst m
    linarith
  · have hp := mul_pos (sub_pos.mpr (lt_of_le_of_ne hi h0)) (show 0 < s-a+b by linarith)
    nlinarith

theorem outer_order {x y p q : ℝ} (growth : x+p < y+q)
    (decay : y-x ≤ p-q) : False := by
  linarith

theorem inner_crossing {K : Type*} [TopologicalSpace K] {S : Set K}
    {r : K → ℝ} {x y : K} (hs : IsConnected S) (hr : ContinuousOn r S)
    (hx : x ∈ S) (hy : y ∈ S) (start : r x < 405) (stop : 405 < r y) :
    ∃ z ∈ S, r z = 405 := by
  exact hs.isPreconnected.intermediate_value hx hy hr ⟨start.le, stop.le⟩

theorem comparison_barrier {x b a X B : ℝ}
    (hit : x + b < Real.sqrt 2 * a) (hx : X ≤ x) (hb : B ≤ b)
    (wide : Real.sqrt 2 * a ≤ X+B) : False := by
  linarith

theorem strip_bounds {q l r a b d : ℝ}
    (h₁ : -1+a < q) (h₂ : 1-b ≤ q) (h₃ : q ≤ 1-d)
    (h₄ : a-b = 2*l) (h₅ : 1 < r+d) : l < q ∧ q < r := by
  constructor <;> linarith

theorem height_square {G : Set ℂ} {A B C D : ℂ} {u : ℝ}
    (ha : A ∈ G) (hb : B ∈ G) (hc : C ∈ G) (hd : D ∈ G)
    (nz : C-B ≠ 0) (h : C-A = Complex.I*(B-A))
    (ray : D = B+(u : ℂ)*(C-A)) (one : u = 1) :
    Exchange.HasCenteredSquare G := by
  rw [one, Complex.ofReal_one, one_mul] at ray
  apply Exchange.square_of_centered_diagonals hb hd hc ha nz
  · have z : Complex.I*(C-A) = -(B-A) := by
      rw [h, ← mul_assoc, Complex.I_mul_I]
      ring
    linear_combination -ray - z - h
  · linear_combination ray

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {P L : Set Y} {u : Y → ℝ}

/-- A disconnected pair of initial contact sets gives an isolator.
    Every such isolator carries a conserved count on the base and
    the geometric obstructions exclude its possible exits. -/
theorem marked_transfer {X : Type*} [MetricSpace X] [CompactSpace X]
    {start outer inner : Set X}
    (cp : IsClosed P) (cl : IsClosed L)
    (cs : IsClosed start) (co : IsClosed outer) (ci : IsClosed inner)
    (F : Set Y → Set X)
    (selected : ∀ U, IsClopen U → P ⊆ U → Disjoint U L →
      IsClopen (F U) ∧ start ⊆ F U)
    (balance : ∀ U : Set Y, IsClopen U → P ⊆ U → Disjoint U L →
      ∃ q : Set X → ℤ,
        (∀ V, IsClopen V → start ⊆ V → Disjoint V (outer ∩ F U) → Disjoint V (inner ∩ F U) → q V = -1) ∧
        (∀ V, IsClopen V → q V = 0))
    (exclude : ∀ U, IsClopen U → P ⊆ U → Disjoint U L →
      ∀ S : Set X, IsCompact S → IsConnected S → (start ∩ S).Nonempty → S ⊆ F U →
        ¬ ((outer ∩ S).Nonempty ∨ (inner ∩ S).Nonempty)) :
    ∃ S : Set Y, IsCompact S ∧ IsConnected S ∧ (P ∩ S).Nonempty ∧ (L ∩ S).Nonempty := by
  apply SpiralCancellation.transport cp cl (fun _ => 0) (-1) (by decide) _ (by simp)
  intro U op a b
  obtain ⟨q, d, e⟩ := balance U op a b
  obtain ⟨fc, sf⟩ := selected U op a b
  obtain ⟨S,h,k,l,t⟩ := NestedTransport.pivot_exit cs
    (co.inter fc.isClosed) (ci.inter fc.isClosed) q d e
  have sub : S ⊆ F U := by
    obtain ⟨x,hx,hS⟩ := l
    exact (k.isPreconnected.subset_connectedComponent hS).trans
      (fc.connectedComponent_subset (sf hx))
  apply (exclude U op a b S h k l sub _).elim
  rcases t with ⟨x,⟨e₁,_⟩,s₁⟩ | ⟨x,⟨e₂,_⟩,s₂⟩
  · exact Or.inl ⟨x,e₁,s₁⟩
  · exact Or.inr ⟨x,e₂,s₂⟩

omit [CompactSpace Y] in
theorem height_range {S : Set Y} (c : ContinuousOn u S) (s : IsConnected S)
    (p : (P ∩ S).Nonempty) (l : (L ∩ S).Nonempty)
    (hp : ∀ x ∈ P, u x < 95/100) (hl : ∀ x ∈ L, 101/100 < u x) :
    Icc (95/100) (101/100) ⊆ u '' S := by
  obtain ⟨x,hx,v⟩ := p
  obtain ⟨y,hy,w⟩ := l
  intro t ht
  exact s.isPreconnected.intermediate_value v w c
    ⟨(hp x hx).le.trans ht.1, ht.2.trans (hl y hy).le⟩

omit [CompactSpace Y] [MetricSpace Y] in
theorem family_square {S : Set Y} {G : Set ℂ} {A B C D : Y → ℂ}
    (r : Icc (95/100) (101/100) ⊆ u '' S)
    (contact : ∀ x ∈ S, A x ∈ G ∧ B x ∈ G ∧ C x ∈ G ∧ D x ∈ G)
    (sep : ∀ x ∈ S, C x - B x ≠ 0)
    (tri : ∀ x ∈ S, C x - A x = Complex.I*(B x - A x))
    (ray : ∀ x ∈ S, D x = B x + (u x : ℂ)*(C x - A x)) :
    Exchange.HasCenteredSquare G := by
  obtain ⟨x,hx,one⟩ := r (show (1 : ℝ) ∈ Icc (95/100) (101/100) by
    constructor <;> norm_num)
  obtain ⟨a,b,c,d⟩ := contact x hx
  exact height_square a b c d (sep x hx) (tri x hx) (ray x hx) one


/-- The analytic isolators for the cap supply a continuous branch, face
    signs, contacts and bounds. The same mark gives the square and the
    numerical side bound. Angles use degrees here. -/
theorem middle_cap_square {G : Set ℂ} {A B C D : ℝ → ℂ} {v : ℝ → ℝ}
    (cont : ContinuousOn v (Icc (2614/1000) (2616/1000)))
    (left : 1 < v (2614/1000)) (right : v (2616/1000) < 1)
    (data : ∀ t ∈ Icc (2614/1000) (2616/1000),
      A t ∈ G ∧ B t ∈ G ∧ C t ∈ G ∧ D t ∈ G ∧
      C t-A t = Complex.I*(B t-A t) ∧ D t = B t + (v t : ℂ)*(C t-A t) ∧
      2819/100 < ‖B t-A t‖ ∧ ‖B t-A t‖ < 2821/100) :
    ∃ t ∈ Ioo (2614/1000) (2616/1000), v t = 1 ∧
      2819/100 < ‖B t-A t‖ ∧ ‖B t-A t‖ < 2821/100 ∧
      D t = B t + C t - A t ∧ Exchange.HasCenteredSquare G := by
  have order : (2614:ℝ)/1000 ≤ 2616/1000 := by norm_num
  obtain ⟨t,ht,one⟩ := intermediate_value_Icc' order cont
    (show (1:ℝ) ∈ Icc (v (2616/1000)) (v (2614/1000)) from ⟨right.le,left.le⟩)
  obtain ⟨a,b,c,d,h,k,l,r⟩ := data t ht
  have nz : C t - B t ≠ 0 := by
    intro eq
    have z : (1-Complex.I)*(B t-A t) = 0 := by linear_combination h - eq
    have non : (1:ℂ)-Complex.I ≠ 0 := by
      intro e
      have f := congrArg Complex.re e
      simp at f
    rw [(mul_eq_zero.mp z).resolve_left non, norm_zero] at l
    norm_num at l
  refine ⟨t, ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩, one, l, r, ?_,
    height_square a b c d nz h k one⟩
  · intro e
    rw [e,one] at left
    exact lt_irrefl _ left
  · intro e
    rw [e] at one
    exact right.ne one
  · rw [k, one, Complex.ofReal_one, one_mul]
    ring

end SquarePeg.MarkedHeight
