import SquarePeg.NestedGap

/-! # A bound on successive bracketing families in one direction -/
noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Exchange Transport

variable {γ : ℝ → ℂ} {a : Sectors γ} {j o : Test} {p : Plane}
  {K L : Set Plane} {d e g b c : ℝ}

/-- One wall contact of the previous family lies strictly between two
wall contacts of the next one. The other contacts can fold. -/
structure Layer (a : Sectors γ) (e : ℝ) (j o : Test) (K L : Set Plane) : Prop where
  sign : e = 1 ∨ e = -1
  opposing : Opposing j o
  inner : Protected j a K
  outer : Protected o a L
  bracket : ∃ d, Leaning j K d e ∧ Leaning o L d e ∧
    ∃ p ∈ K, base j p = d ∧
    ∃ q ∈ L, base o q = d ∧ reading o a q < reading j a p ∧
    ∃ r ∈ L, base o r = d ∧ reading j a p < reading o a r

/-- A strict missing sign on just the F family already forbids
coincidence, even if the curve has a square elsewhere. -/
private theorem disjoint_marks (h : Calibrated a) (f : Protected Test.F a K)
    (g : Protected Test.E a L) {p : Plane} (x : p ∈ K) {q : Plane} (y : q ∈ L)
    (b : base Test.F p = base Test.E q)
    (r : reading Test.F a p = reading Test.E a q) : False := by
  have t := (read _ h (f.actual x)).2.1.trans
    ((congrArg γ r).trans (read _ h (g.actual y)).2.1.symm)
  have u := congrArg γ b
  rw [base_actual _ h,base_actual _ h] at u
  change γ p.1 = γ q.2 at u
  change γ p.2 + Complex.I * (γ p.2 - γ p.1) =
    γ q.1 + Complex.I * (γ q.2 - γ q.1) at t
  rw [← u] at t
  have z : a.ρ (companion Test.F γ p) = 0 := (a.boundary _).mpr ⟨q.1,(partner t).symm⟩
  rcases f.side with l|l
  · exact (l p x).ne z
  exact (l p x).ne' z

theorem Layer.shield (f : Layer a e j o K L) (h : Calibrated a) :
    ∃ d, Shields (project j a d e K) (project o a d e L) := by
  obtain ⟨d,x,y,p,hp,bp,q,hq,bq,lo,r,hr,br,hi⟩ := f.bracket
  have ne : e ≠ 0 := by rcases f.sign with rfl|rfl <;> norm_num
  have i := f.inner.actual
  have v := f.outer.actual
  refine ⟨d,project_cont h _ _ _ i,project_cont h _ _ _ v,
    project_inj h f.opposing.product.2.1 ne v,fun z => x z.property,
    fun z => y z.property,?_,⟨p,hp⟩,by simp [project,bp],
    ⟨_,⟨⟨r,hr⟩,rfl⟩,by simp [project,br],hi⟩,
    ⟨_,⟨⟨q,hq⟩,rfl⟩,by simp [project,bq],lo⟩⟩
  rintro z ⟨w,eq⟩
  have eb := equal_base ne (congrArg Complex.re eq)
  have er : reading o a w.val = reading j a z.val := congrArg Complex.im eq
  rcases f.opposing with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact disjoint_marks h f.inner f.outer z.property w.property eb.symm er.symm
  exact disjoint_marks h f.outer f.inner w.property z.property eb er

theorem Layer.advance (f : Layer a e j o K L) (h : Calibrated a)
    (hp : p ∈ K) :
    ∃ q ∈ L, acuteGap a j p = acuteGap a o q ∧ e * base j p < e * base o q := by
  obtain ⟨_,s⟩ := f.shield h
  obtain ⟨_,onto,r⟩ := s.same_gap f.inner f.outer f.sign
  obtain ⟨q,m⟩ := onto.onto ⟨p,hp⟩
  exact ⟨_,q.property,r _ m⟩

/-- Arbitrarily long finite chains suffice. No common positive lower
bound on the original families' leg lengths is required. -/
theorem layer_bound (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (hg : g ∈ Ioo (0:ℝ) 1) (b c : ℝ) :
    ∃ η > 0, ∀ (N : ℕ) (j : ℕ → Test) (K : ℕ → Set Plane) (e : ℝ),
      (∀ n < N, Layer a e (j n) (j (n+1)) (K n) (K (n+1))) →
      (∀ n ≤ N, ∀ p ∈ K n, base (j n) p ∈ Icc b c) →
      (∃ p ∈ K 0, acuteGap a (j 0) p = g) → N * η ≤ c-b := by
  obtain ⟨η,ep,sep⟩ := fixed_gap_separation h miss hg b c
  refine ⟨η,ep,?_⟩
  rintro N j K e step chart ⟨p,hp,gp⟩
  have start := chart 0 (Nat.zero_le _) p hp
  have run (n : ℕ) (hn : n ≤ N) :
      ∃ q ∈ K n, acuteGap a (j n) q = g ∧
        n * η ≤ e * base (j n) q - e * base (j 0) p := by
    induction n with
    | zero => exact ⟨p,hp,gp,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq,gq,le⟩ := ih (Nat.le_of_succ_le hn)
      have f := step n hn
      obtain ⟨r,hr,t,u⟩ := f.advance h hq
      have gr := t.symm.trans gq
      have l := sep f.opposing (f.inner.actual hq) (f.outer.actual hr) gq gr
        (chart _ (Nat.le_of_succ_le hn) _ hq) (chart _ hn _ hr)
      refine ⟨r,hr,gr,?_⟩
      rw [Nat.cast_succ, add_mul,one_mul]
      rcases f.sign with rfl|rfl
      · rw [abs_of_pos (by linarith only [u])] at l
        linarith only [l,le]
      rw [abs_of_neg (by linarith only [u])] at l
      linarith only [l,le]
  obtain ⟨q,hq,_,le⟩ := run N le_rfl
  have last := chart N le_rfl q hq
  by_cases z : N = 0
  · simp [z,sub_nonneg.mpr (start.1.trans start.2)]
  rcases (step 0 (Nat.pos_of_ne_zero z)).sign with rfl|rfl <;>
    linarith only [start.1,start.2,last.1,last.2,le]

end SquarePeg.Nested
end
