import SquarePeg.NestedDrop
import SquarePeg.NestedSmall

/-! # Descending in gap while the entire original base interval survives -/
noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Transport Exchange ChartBundle

variable {γ : ℝ → ℂ} {a : Sectors γ} {b c M : ℝ} {P : Test → Set Plane}

/-- For every positive threshold, enough successive layers yield a
connected sweep below that threshold. The walls and their directions
may change. Only the starting base range and upper gap bound are fixed. -/
theorem descend (h : Calibrated a) (miss : ¬ CommonMarks a P b c)
    (hi : M < 1) {δ : ℝ} (lo : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (j : ℕ → Test) (K : ℕ → Set Plane) (e : ℕ → ℝ),
      (∀ n ≤ N, K n ⊆ P (j n)) →
      (∀ n < N, Layer a (e n) (j n) (j (n+1)) (K n) (K (n+1))) →
      base (j 0) '' K 0 = Icc b c → (∀ p ∈ K 0, acuteGap a (j 0) p ≤ M) →
      ∃ A ⊆ K N, IsCompact A ∧ IsConnected A ∧ base (j N) '' A = Icc b c ∧
        ∀ q ∈ A, acuteGap a (j N) q < δ := by
  obtain ⟨η,ep,sep⟩ := drop_separation miss lo hi
  obtain ⟨N,t⟩ := exists_nat_gt (max (M/η) 0)
  have np : 0 < N := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) t)
  have bound := (div_lt_iff₀ ep).mp (lt_of_le_of_lt (le_max_left _ _) t)
  refine ⟨N,np,?_⟩
  intro j K e inc step span init
  have run (n : ℕ) (hn : n ≤ N) :
      ∃ A ⊆ K n, IsCompact A ∧ IsConnected A ∧ base (j n) '' A = Icc b c ∧
        ∀ q ∈ A, acuteGap a (j n) q ≤ M ∧
          (δ ≤ acuteGap a (j n) q → acuteGap a (j n) q + n * η ≤ M) := by
    induction n with
    | zero =>
      have i := (step 0 np).inner
      exact ⟨_,Subset.rfl,i.compact,i.connected,span,fun q m =>
        ⟨init q m,fun _ => by simpa using init q m⟩⟩
    | succ n ih =>
      obtain ⟨A,sub,k,cn,r,v⟩ := ih (Nat.le_of_succ_le hn)
      have f := step n hn
      obtain ⟨B,u,kb,cb,eq,prev⟩ := f.drop h sub k cn
      refine ⟨B,u,kb,cb,eq.trans r,?_⟩
      intro q mq
      obtain ⟨p,mp,s,d⟩ := prev q mq
      have top := (v p mp).1
      refine ⟨d.le.trans top,fun l => ?_⟩
      have mem : base (j n) p ∈ Icc b c := r ▸ mem_image_of_mem (base (j n)) mp
      have diff := sep f.opposing (inc n (Nat.le_of_succ_le hn) (sub mp))
        (inc _ hn (u mq))
        s mem ⟨l.trans d.le,top⟩ ⟨l,d.le.trans top⟩
      rw [abs_of_neg (sub_neg.mpr d)] at diff
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [diff,(v p mp).2 (l.trans d.le)]
  obtain ⟨A,u,k,cn,r,v⟩ := run N le_rfl
  refine ⟨A,u,k,cn,r,fun q mq => lt_of_not_ge fun big => ?_⟩
  linarith only [lo,big,(v q mq).2 big,bound]

/-- Within P the bound is independent of the successive families, choice of wall,
and sign of the half-plane. No global bound on later anchors is needed. -/
theorem finite_layers (D : ChartData γ) (h : Calibrated a)
    (miss : ¬ CommonMarks a P b c) (bc : b < c) (hi : M < 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (j : ℕ → Test) (K : ℕ → Set Plane) (e : ℕ → ℝ),
      (∀ n ≤ N, K n ⊆ P (j n)) →
      base (j 0) '' K 0 = Icc b c → (∀ p ∈ K 0, acuteGap a (j 0) p ≤ M) →
      ¬ (∀ n < N, Layer a (e n) (j n) (j (n+1)) (K n) (K (n+1))) := by
  obtain ⟨δ,dp,stop⟩ := small_excluded D h bc
  obtain ⟨N,np,t⟩ := descend h miss hi dp
  refine ⟨N,np,?_⟩
  intro j K e inc span init step
  obtain ⟨A,sub,_,cn,r,tiny⟩ := t j K e inc step span init
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero np.ne'
  have f := step n (Nat.lt_succ_self n)
  exact stop f.opposing.product.2.1 (sub.trans f.outer.actual) cn r.ge tiny

/-- A common pair must occur in the closures of the two sets of
marks. Even unbounded growth of the lift does not avoid the conclusion.
The first layer supplies a nontrivial interval without an extra assumption. -/
theorem common_of_layers (D : ChartData γ) (h : Calibrated a)
    {j : ℕ → Test} {K : ℕ → Set Plane} {e : ℕ → ℝ}
    (step : ∀ n, Layer a (e n) (j n) (j (n+1)) (K n) (K (n+1)))
    (inc : ∀ n, K n ⊆ P (j n)) :
    ∃ b c, b < c ∧ base (j 1) '' K 1 = Icc b c ∧ CommonMarks a P b c := by
  have f := step 0
  have v := f.outer
  obtain ⟨d,_,_,p,hp,bp,q,hq,bq,_⟩ := f.bracket
  obtain ⟨r,hr,_,ahead⟩ := f.advance h hp
  have diff : base (j 1) q ≠ base (j 1) r := by
    intro eq
    rw [← eq,bq,bp] at ahead
    exact (lt_irrefl _ ahead)
  have cb := (base_cont (j 1)).continuousOn (s := K 1)
  obtain ⟨x,hx,low⟩ := v.compact.exists_isMinOn v.connected.nonempty cb
  obtain ⟨y,hy,high⟩ := v.compact.exists_isMaxOn v.connected.nonempty cb
  have lt : base (j 1) x < base (j 1) y := by
    rcases lt_or_gt_of_ne diff with l|l
    · exact (low hq).trans_lt (l.trans_le (high hr))
    exact (low hr).trans_lt (l.trans_le (high hq))
  have im : base (j 1) '' K 1 = Icc (base (j 1) x) (base (j 1) y) := by
    refine Subset.antisymm ?_ (v.connected.isPreconnected.intermediate_value hx hy cb)
    rintro _ ⟨z,m,rfl⟩
    exact ⟨low m,high m⟩
  refine ⟨_,_,lt,im,?_⟩
  by_contra no
  have cg : ContinuousOn (acuteGap a (j 1)) (K 1) :=
    ((continuous_read _ h).mono v.actual).sub cb
  obtain ⟨w,hw,top⟩ := v.compact.exists_isMaxOn v.connected.nonempty cg
  obtain ⟨N,_,stop⟩ := finite_layers D h no lt (acuteGap_mem h (v.actual hw)).2
  exact stop (fun n => j (n+1)) (fun n => K (n+1)) (fun n => e (n+1))
    (fun n _ => inc (n+1)) im (fun _ m => top m) (fun n _ => step (n+1))

/-- A chain of genuine successive bracketing families forces a
nondegenerate square on the same curve. -/
theorem square_of_layers (D : ChartData γ) (h : Calibrated a)
    {j : ℕ → Test} {K : ℕ → Set Plane} {e : ℕ → ℝ}
    (step : ∀ n, Layer a (e n) (j n) (j (n+1)) (K n) (K (n+1))) :
    HasCenteredSquare (range γ) := by
  let P := fun o => {p | ∃ n, j n = o ∧ p ∈ K n}
  obtain ⟨_,_,_,_,m⟩ := common_of_layers D h step (P := P)
    (fun n _ hp => ⟨n,rfl,hp⟩)
  apply m.square h
  rintro _ _ ⟨n,rfl,hp⟩
  exact (step n).inner.actual hp

end SquarePeg.Nested
end
