import SquarePeg.SidePassage
import SquarePeg.SpiralCancellation

/-! # Ordered pairs of observer crossings

The planar winding labels and the cylinder map are paper inputs.
Inverting a crossing has no effect on its reflection.
-/
namespace SquarePeg.OrderedObservers
open Set

inductive Color | R | T deriving DecidableEq
open Color

def step : Color → ℤ → ℤ
  | R, x => -x
  | T, x => 2-x

def run : List Color → ℤ → ℤ
  | [], x => x
  | c :: cs, x => run cs (step c x)

theorem involution (c : Color) (x : ℤ) : step c (step c x) = x := by
  cases c <;> simp [step]

theorem run_append (u v : List Color) (x : ℤ) :
    run (u ++ v) x = run v (run u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (step c x)

theorem cancel_pair (u v : List Color) (c : Color) (x : ℤ) :
    run (u ++ c :: c :: v) x = run (u ++ v) x := by
  rw [run_append, run_append, run, run, involution]

def oddRun : ℕ → Color → List Color
  | 0, c => [c]
  | n+1, c => c :: c :: oddRun n c

theorem odd_action (n : ℕ) (c : Color) (x : ℤ) :
    run (oddRun n c) x = step c x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [oddRun, run, run, involution, ih]

/-- Each entry stores the numbers of pairs in the two odd runs. -/
def block (p : ℕ × ℕ) := oddRun p.1 R ++ oddRun p.2 T

theorem model_lengths :
    (block (4,10)).length = 30 ∧ (block (5,9)).length = 30 ∧
    (block (5,7)).length = 26 := by decide

theorem block_action (p : ℕ × ℕ) (x : ℤ) : run (block p) x = x+2 := by
  rw [block, run_append, odd_action, odd_action, step, step]
  omega

def word : List (ℕ × ℕ) → List Color
  | [] => []
  | p :: ps => block p ++ word ps

theorem word_action (l : List (ℕ × ℕ)) (x : ℤ) :
    run (word l) x = x + 2*(l.length : ℤ) := by
  induction l generalizing x with
  | nil => simp [word, run]
  | cons p ps ih =>
    rw [word, run_append, block_action, ih, List.length_cons]
    push_cast
    ring

theorem no_fixed_point (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (x : ℤ) :
    run (word (p :: ps)) x ≠ x := by
  rw [word_action, List.length_cons]
  push_cast
  omega

theorem rotate_fixed (u v : List Color) {x : ℤ} (h : run (v ++ u) x = x) :
    run (u ++ v) (run v x) = run v x := by
  rw [run_append] at h
  rw [run_append, h]

/-- The macro end must connect to contact or to an unaccounted end.
The row homotopy in an isolating clopen piece is a paper hypothesis. -/
theorem ordered_transport {K : Type*} [MetricSpace K] [CompactSpace K]
    {I J : Set K} (ci : IsClosed I) (cj : IsClosed J)
    (p : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (isolate : ∀ U, IsClopen U → I ⊆ U → Disjoint U J →
      ∃ x, run (word (p :: ps)) x = x) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ (I ∩ S).Nonempty ∧ (J ∩ S).Nonempty := by
  by_contra no
  obtain ⟨U,o,h,d⟩ := (OuterArc.clopen_separation_iff ci cj).mpr (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy hj
    exact no ⟨connectedComponent x, isClosed_connectedComponent.isCompact,
      isConnected_connectedComponent, ⟨x,hx,mem_connectedComponent⟩, y,hj,hy⟩)
  obtain ⟨x,hx⟩ := isolate U o h d
  exact no_fixed_point p ps x hx

open LocalDegree AnglePassage

/-- Even if the total weight is zero, the ordered obstruction forces
a positive piece. The planar tube extension supplies the last hypothesis. -/
theorem positive_piece {K : Type*} [MetricSpace K]
    (d : Weight K ℤ) (bal : d.val univ = 0)
    (p : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (extendRows : (∀ U, IsClopen U → d.val U = 0) →
      ∃ x, run (word (p :: ps)) x = x) :
    ∃ U, IsClopen U ∧ 0 < d.val U := by
  by_contra h
  have nonpos : ∀ U, IsClopen U → d.val U ≤ 0 := by
    intro U c
    exact le_of_not_gt (fun pos => h ⟨U,c,pos⟩)
  obtain ⟨x,hx⟩ := extendRows (by
    intro U c
    have a := d.add U Uᶜ c c.compl disjoint_compl_right
    rw [union_compl_self, bal] at a
    exact le_antisymm (nonpos U c) (by linarith [nonpos Uᶜ c.compl]))
  exact no_fixed_point p ps x hx

/-- Positive clopen degree persists on one component meeting the
model ends and the target. Neither endpoint set needs to be finite. -/
theorem positive_transport {K : Type*} [MetricSpace K] [CompactSpace K]
    (d : Weight K ℤ) (bal : d.val univ = 0)
    (p : ℕ × ℕ) (ps : List (ℕ × ℕ))
    (extendRows : (∀ U, IsClopen U → d.val U = 0) →
      ∃ x, run (word (p :: ps)) x = x)
    {I J : Set K} (ci : IsClosed I) (cj : IsClosed J)
    (away : ∀ U, IsClopen U → Disjoint U I → d.val U = 0)
    (conserve : ∀ U, IsClopen U → Disjoint U J → d.val U = 0) :
    ∃ x, PositiveAt d x ∧ (connectedComponent x ∩ I).Nonempty ∧
      (connectedComponent x ∩ J).Nonempty := by
  obtain ⟨U,c,h⟩ := positive_piece d bal p ps extendRows
  obtain ⟨x,_,a⟩ := SidePassage.active_piece d c h
  exact ⟨x,a,meets a ci (fun V v e => (away V v e).le),
    meets a cj (fun V v e => (conserve V v e).le)⟩

/-- Index levels by increasing domain size, for example by negated gap.
The fixed compact seed embeds into every level. No countability is needed. -/
theorem common_positive_seed {ι S : Type*} [LinearOrder ι] [Nonempty ι]
    [TopologicalSpace S] [CompactSpace S]
    {L : ι → Type*} [∀ i, MetricSpace (L i)] [∀ i, CompactSpace (L i)]
    (a : ∀ i, S → L i) (ca : ∀ i, Continuous (a i))
    (d : ∀ i, Weight (L i) ℤ)
    (active : ∀ i, ∃ q, PositiveAt (d i) q)
    (seen : ∀ i q, PositiveAt (d i) q → ∃ x, a i x ∈ connectedComponent q)
    (compat : ∀ i j, i ≤ j → ∃ f : L i → L j, Continuous f ∧
      (∀ x, f (a i x) = a j x) ∧
      ∀ U, IsClopen U → (d j).val U = (d i).val (f ⁻¹' U)) :
    ∃ x, ∀ i, PositiveAt (d i) (a i x) := by
  classical
  have fit : ∀ n : ℕ, ∀ F : Finset ι, F.card ≤ n → ∀ j, (∀ i ∈ F, i ≤ j) →
      ∀ q, PositiveAt (d j) q → ∃ x, a j x ∈ connectedComponent q ∧
        ∀ i ∈ F, PositiveAt (d i) (a i x) := by
    intro n
    induction n with
    | zero =>
      intro F size j _ q hq
      obtain ⟨x,hx⟩ := seen j q hq
      have emp := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
      exact ⟨x,hx,by simp [emp]⟩
    | succ n ih =>
      intro F size j bound q hq
      by_cases hn : F.Nonempty
      · let k := F.max' hn
        have hk : k ∈ F := Finset.max'_mem F hn
        obtain ⟨f,c,link,agree⟩ := compat k j (bound k hk)
        obtain ⟨p,hp,fp⟩ := SidePassage.lift_positive (d k) (d j) c agree hq
        have small : (F.erase k).card ≤ n := by
          rw [Finset.card_erase_of_mem hk]
          omega
        obtain ⟨x,hx,ok⟩ := ih (F.erase k) small k
          (fun i hi => Finset.le_max' F i (Finset.mem_of_mem_erase hi)) p hp
        refine ⟨x,?_,?_⟩
        · have h := c.mapsTo_connectedComponent p hx
          rwa [link,← connectedComponent_eq fp] at h
        · intro i hi
          by_cases e : i = k
          · subst i
            intro V o sub
            rw [← connectedComponent_eq hx] at sub
            exact hp V o sub
          · exact ok i (Finset.mem_erase.mpr ⟨e,hi⟩)
      · obtain ⟨x,hx⟩ := seen j q hq
        exact ⟨x,hx,fun i hi => False.elim (hn ⟨i,hi⟩)⟩
  by_contra! hnoseed
  let U := fun i => {x : S | PositiveAt (d i) (a i x)}ᶜ
  have op : ∀ i, IsOpen (U i) := fun i =>
    ((SidePassage.active_closed (d i)).preimage (ca i)).isOpen_compl
  obtain ⟨F,cov⟩ := (isCompact_univ : IsCompact (univ : Set S)).elim_finite_subcover U op
    (by
      intro x _
      obtain ⟨i,h⟩ := hnoseed x
      exact mem_iUnion.mpr ⟨i,h⟩)
  obtain ⟨j,bound⟩ : ∃ j, ∀ i ∈ F, i ≤ j := by
    by_cases hn : F.Nonempty
    · exact ⟨F.max' hn,fun i hi => Finset.le_max' F i hi⟩
    · exact ⟨Classical.arbitrary ι,fun i hi => False.elim (hn ⟨i,hi⟩)⟩
  obtain ⟨q,hq⟩ := active j
  obtain ⟨x,_,ok⟩ := fit F.card F le_rfl j bound q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cov (mem_univ x))
  obtain ⟨h,bad⟩ := mem_iUnion.mp hi
  exact (show ¬ PositiveAt (d i) (a i x) from bad) (ok i h)

/-- Remove only the small configurations outside the relative cap.
U is the open interval of observer positions and V includes its ends.
The strict inequalities describe the same set as the weak ones. -/
theorem remove_small {K : Type*} [TopologicalSpace K] {U V : Set K}
    (o : IsOpen U) (c : IsClosed V) (sub : U ⊆ V) {s r : K → ℝ} {b : ℝ}
    (cs : Continuous s) (cr : Continuous r)
    (small : ∀ x ∈ V, r x < 200*b)
    (wall : ∀ x, s x ≤ b → r x ≠ 200*s x)
    (ends : ∀ x ∈ V, 200*s x < r x → x ∈ U) :
    IsClopen (U ∩ {x | 200*s x < r x}) := by
  have eq : U ∩ {x | 200*s x < r x} = V ∩ {x | 200*s x ≤ r x} := by
    ext x
    constructor
    · rintro ⟨u,h⟩
      change 200*s x < r x at h
      exact ⟨sub u, h.le⟩
    · rintro ⟨v,h⟩
      change 200*s x ≤ r x at h
      have sb : s x ≤ b := by linarith [small x v]
      have t := lt_of_le_of_ne h (Ne.symm (wall x sb))
      exact ⟨ends x v t,t⟩
  have cm : Continuous (fun x => 200*s x) := continuous_const.mul cs
  refine ⟨?_,o.inter (isOpen_lt cm cr)⟩
  rw [eq]
  exact c.inter (isClosed_le cm cr)

/-- In the second observer family the two opposite turns determine
horizontal order in the graph chart. The square then fixes the heights. -/
theorem second_heights {A B C : ℂ} (tri : C-A = Complex.I*(B-A))
    (ba : B.re < A.re) (ac : A.re < C.re) :
    B.im < A.im ∧ C.im < A.im := by
  have r := congrArg Complex.re tri
  have i := congrArg Complex.im tri
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul] at r i
  constructor <;> linarith

theorem second_turn {a b : ℝ} (h : a = 90+360*(-1)) (k : b = 45+360*1) :
    a = -270 ∧ b = 405 := by
  constructor <;> linarith

/-- The three model openings and their complementary phases miss all
quarter-turn and lost-mark residues. -/
theorem phase_separation {d : ℤ} (hd : d = 216 ∨ d = 243 ∨ d = 252)
    {p q : ℤ} (hp : p = 0 ∨ p = d) (hq : q = 0 ∨ q = d) (j : ℤ) :
    p-q ≠ 90+360*j ∧ p-q ≠ 135+360*j ∧ p-q ≠ 225+360*j := by
  omega

end SquarePeg.OrderedObservers
