import SquarePeg.FoldTransport
import SquarePeg.SidePasting

/-! From the two geometric loops and continuous zero labels to the two
signed rows. Adapted partitions are constructed, even if a complete
subinterval of either loop lies on the other. -/

noncomputable section
namespace SquarePeg.FoldTransport
open Set Real Mirror LocalDegree TurningSectors
open scoped unitInterval

structure SectionData where
  L : Mirror.Loop
  f : Window → ℝ
  cf : Continuous f
  j : Zeros f → ℤ
  cj : Continuous j
  high : ∀ z : Zeros f, z.val.2 = 0 → j z = 0
  wall : ∀ z : Zeros f, z.val.1 = 1 → j z = 0
  p : I → Window
  cp : Continuous p
  ends : ∀ t : I, t = 0 ∨ t = 1 → ∀ h : f (p t) = 0, j ⟨p t,h⟩ = 0

namespace SectionData
variable (D : SectionData)

def row := degree D.cf D.cj low_cont

def At (t : I) (m : ℤ) := ∀ h : D.f (D.p t) = 0, D.j ⟨D.p t,h⟩ = m

theorem grid :
    ∃ (t : ℕ → I) (n : ℕ) (m : ℕ → ℤ), t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧
      ∀ i, ∀ x ∈ Icc (t i) (t (i+1)), D.At x (m i) := by
  let V (m : ℤ) : Set I := {x | D.At x m}
  have op (m : ℤ) : IsOpen (V m) := by
    have c : IsClosed {x | D.f x = 0} := isClosed_eq D.cf continuous_const
    have d : IsClosed {z : Zeros D.f | D.j z ≠ m} :=
      (isOpen_discrete ({m} : Set ℤ)).isClosed_compl.preimage D.cj
    have e : V m = (D.p ⁻¹' (Subtype.val '' {z : Zeros D.f | D.j z ≠ m}))ᶜ := by
      ext x
      constructor
      · rintro (h : D.At x m) ⟨⟨y,hy⟩,hne,rfl'⟩
        change y = D.p x at rfl'
        subst y
        exact hne (h hy)
      · intro h hx
        by_contra he
        exact h ⟨⟨D.p x,hx⟩,he,rfl⟩
    rw [e]
    exact ((c.isClosedMap_subtype_val _ d).preimage D.cp).isOpen_compl
  have cov : univ ⊆ ⋃ i, V i := by
    intro x _
    apply mem_iUnion.mpr
    by_cases h : D.f (D.p x) = 0
    · exact ⟨D.j ⟨D.p x,h⟩,fun _ => rfl⟩
    exact ⟨0,fun k => (h k).elim⟩
  obtain ⟨t,h0,mt,⟨N,hN⟩,ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval op cov
  choose m hm using ht
  exact ⟨t,N,m,h0,hN N le_rfl,mt,fun i _ hx => hm i hx⟩

structure Partition where
  n : ℕ
  t : ℕ → I
  m : ℕ → ℤ
  start : t 0 = 0
  stop : t n = 1
  step : ∀ i < n, t i ≤ t (i+1)
  tag : ∀ i < n, ∀ x ∈ Icc (t i) (t (i+1)), D.At x (m i)
  edge : ∀ i ≤ n, D.At (t i) 0

/-- Retain a vertex only at a change of label. A discarded vertex
becomes a repeated copy of the preceding retained vertex. -/
theorem partition_exists : Nonempty D.Partition := by
  obtain ⟨t,n,m,h0,hn,mt,tag⟩ := D.grid
  let u : ℕ → I := Nat.rec (t 0)
    (fun i a => if i+1 = n ∨ m i ≠ m (i+1) then t (i+1) else a)
  have step (i : ℕ) : u (i+1) = if i+1 = n ∨ m i ≠ m (i+1) then t (i+1) else u i := rfl
  have aux (i : ℕ) (hi : i < n) :
      u i ≤ t i ∧ ∀ x ∈ Icc (u i) (t (i+1)), D.At x (m i) := by
    induction i with
    | zero => exact ⟨le_rfl,tag 0⟩
    | succ i ih =>
      obtain ⟨le,h⟩ := ih (by omega)
      rw [step]
      split
      · exact ⟨le_rfl,tag _⟩
      next he =>
        refine ⟨le.trans (mt (Nat.le_succ _)),fun x hx => ?_⟩
        rcases le_total x (t (i+1)) with a|a
        · rw [← not_ne_iff.mp (not_or.mp he).2]
          exact h x ⟨hx.1,a⟩
        exact tag (i+1) x ⟨a,hx.2⟩
  refine ⟨⟨n,u,m,h0,?_,?_,?_,?_⟩⟩
  · cases n with
    | zero => exact hn
    | succ k => rw [step,if_pos (Or.inl rfl),hn]
  · intro i hi
    rw [step]
    split
    · exact (aux i hi).1.trans (mt (Nat.le_succ _))
    · exact le_rfl
  · intro i hi x hx
    apply (aux i hi).2 x
    refine ⟨hx.1,hx.2.trans ?_⟩
    rw [step]
    split
    · exact le_rfl
    · exact (aux i hi).1.trans (mt (Nat.le_succ _))
  · intro i hi
    induction i with
    | zero => exact D.ends _ (.inl h0)
    | succ i ih =>
      rw [step]
      split
      next he =>
        rcases he with e|ne
        · exact D.ends _ (.inr (by rw [e,hn]))
        intro z
        have a := tag i _ (right_mem_Icc.mpr (mt (Nat.le_succ i))) z
        have b := tag (i+1) _ (left_mem_Icc.mpr (mt (Nat.le_succ (i+1)))) z
        exact (ne (a.symm.trans b)).elim
      · exact ih (by omega)

end SectionData

namespace SectionData.Partition
variable {D E : SectionData} (d : D.Partition) (e : E.Partition)

def sub (i : ℕ) (x : I) := min (d.t (i+1)) (max (d.t i) x)

theorem cont (i) : Continuous (d.sub i) :=
  continuous_const.min (continuous_const.max continuous_id)

theorem mem (i) (hi : i < d.n) (x) : d.sub i x ∈ Icc (d.t i) (d.t (i+1)) :=
  ⟨le_min (d.step i hi) (le_max_left _ _),min_le_left _ _⟩

theorem first (i) (hi : i < d.n) : d.sub i 0 = d.t i := by
  unfold sub
  rw [max_eq_left (show (0:I) ≤ d.t i from bot_le),min_eq_right (d.step i hi)]

theorem last (i) : d.sub i 1 = d.t (i+1) := by
  unfold sub
  rw [max_eq_right (show d.t i ≤ (1:I) from le_top),min_eq_left (show d.t (i+1) ≤ (1:I) from le_top)]

def arc (i : ℕ) := if i < d.n then D.L.U ∘ d.sub i else D.L.V
def vertex (i : ℕ) := if i ≤ d.n then D.L.U (d.t i) else D.L.U 0
def label (i : ℕ) := if i < d.n then d.m i else 0

def chain : Chain where
  n := d.n+1
  arc := d.arc
  cont i := by
    unfold arc
    split
    · exact D.L.cu.comp (d.cont i)
    · exact D.L.cv
  pt := d.vertex
  start i hi := by
    unfold arc vertex
    rw [if_pos (show i ≤ d.n by omega)]
    split
    next h => rw [Function.comp_apply,d.first i h]
    next h => rw [show i = d.n by omega,d.stop,D.L.start]
  stop i hi := by
    by_cases h : i < d.n
    · simp only [arc,vertex,if_pos h,if_pos (show i+1 ≤ d.n by omega),Function.comp_apply,d.last]
    · rw [arc,vertex,if_neg h,if_neg (show ¬ i+1 ≤ d.n by omega),D.L.finish]
  close := by
    rw [vertex,vertex,if_neg (Nat.not_succ_le_self _),if_pos (Nat.zero_le _),d.start]
  m := d.label

theorem total {q : ℂ} (off : q ∉ D.L.trace) : d.chain.total q = D.L.total q := by
  have c : Clear (fun t => D.L.U t - q) :=
    ⟨D.L.cu.sub continuous_const, fun t => sub_ne_zero.mpr (fun h => off (h ▸ D.L.u t))⟩
  obtain ⟨l,r⟩ := c.lift
  have a : ∑ i ∈ Finset.range d.n, around (d.arc i) q =
      ∑ i ∈ Finset.range d.n, (l (d.t (i+1)) - l (d.t i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    have p : Reads (fun t => D.L.U (d.sub i t) - q) (l ∘ d.sub i) :=
      ⟨r.1.comp (d.cont i),fun t => r.2 (d.sub i t)⟩
    rw [arc,if_pos h]
    exact p.eval.trans (by rw [Function.comp_apply,Function.comp_apply,d.first i h,d.last])
  change ∑ i ∈ Finset.range (d.n+1), around (d.arc i) q = around D.L.U q + around D.L.V q
  rw [Finset.sum_range_succ,a,Finset.sum_range_sub (fun i => l (d.t i)),
    d.start,d.stop,arc,if_neg (lt_irrefl _)]
  exact congrArg (fun x => x + around D.L.V q) r.eval.symm

def piece (i : ℕ) : I → Window :=
  if i < d.n then D.p ∘ d.sub i else fun _ => D.p 1
def point (i : ℕ) := D.p (d.t (min i d.n))

end SectionData.Partition

namespace SectionData
variable (D E : SectionData)

/-- Only off-curve values are used in the winding normalization. -/
def ReadsInside := ∀ t, D.f (D.p t) ≠ 0 →
    D.L.U t ∉ E.L.trace ∧ E.L.total (D.L.U t) = if D.f (D.p t) ≤ 0 then 0 else 2*π

/-- On the common section both zero labels come from the very same
marked triangle. Hits on the true complementary arc have weight zero. -/
def Agrees :=
  (∀ t u, D.L.U t = E.L.U u →
    ∃ (h : D.f (D.p t) = 0) (k : E.f (E.p u) = 0), D.j ⟨D.p t,h⟩ = E.j ⟨E.p u,k⟩) ∧
  (∀ t u, D.L.U t = E.L.V u → ∃ h : D.f (D.p t) = 0, D.j ⟨D.p t,h⟩ = 0) ∧
  (∀ t u, D.L.V t = E.L.U u → ∃ h : E.f (E.p u) = 0, E.j ⟨E.p u,h⟩ = 0)

namespace Partition
variable {D E} (d : D.Partition) (e : E.Partition)

def cut (h : D.ReadsInside E) : Cut d.chain e.chain where
  f := D.f
  cf := D.cf
  j := D.j
  cj := D.cj
  high := D.high
  wall := D.wall
  p := d.piece
  cp i := by
    rw [piece]
    split
    · exact D.cp.comp (d.cont i)
    · exact continuous_const
  v := d.point
  start i hi := by
    change i < d.n+1 at hi
    rw [piece,point,min_eq_left (show i ≤ d.n by omega)]
    split
    next w => rw [Function.comp_apply,d.first i w]
    next w => rw [show i = d.n by omega,d.stop]
  stop i _ := by
    rw [piece,point]
    split
    next w => rw [min_eq_left (show i+1 ≤ d.n by omega),Function.comp_apply,d.last]
    next w => rw [min_eq_right (show d.n ≤ i+1 by omega),d.stop]
  label i _ t z := by
    change _ = d.label i
    by_cases hi : i < d.n
    · rw [label,if_pos hi]
      have a : d.piece i t = D.p (d.sub i t) := by rw [piece,if_pos hi]; rfl
      exact (show ∀ y, y = D.p (d.sub i t) → ∀ hz : D.f y = 0, D.j ⟨y,hz⟩ = d.m i from
        fun _ eq => eq.symm ▸ d.tag i hi _ (d.mem i hi t)) _ a z
    · rw [label,if_neg hi]
      have a : d.piece i t = D.p 1 := by rw [piece,if_neg hi]
      exact (show ∀ y, y = D.p 1 → ∀ hz : D.f y = 0, D.j ⟨y,hz⟩ = 0 from
        fun _ eq => eq.symm ▸ D.ends 1 (.inr rfl)) _ a z
  winding i _ ne t ht := by
    change d.label i ≠ 0 at ne
    have hi : i < d.n := by
      by_contra hn
      exact ne (if_neg hn)
    rw [label,if_pos hi] at ne
    have off : D.f (D.p (d.sub i t)) ≠ 0 := by
      intro z
      apply ne
      refine (d.tag i hi _ (d.mem i hi t) z).symm.trans ?_
      have endpoint : D.At (d.sub i t) 0 := by
        rcases ht with rfl|rfl
        · rw [d.first i hi]
          exact d.edge i hi.le
        rw [d.last]
        exact d.edge _ hi
      exact endpoint z
    obtain ⟨a,b⟩ := h _ off
    change e.chain.total (d.arc i t) = if D.f (d.piece i t) ≤ 0 then 0 else 2*π
    rw [arc,piece,if_pos hi,if_pos hi,Function.comp_apply,Function.comp_apply,e.total a,b]

theorem matched (a : D.Agrees E) (i k : ℕ) (s t : I)
    (hit : d.chain.arc i s = e.chain.arc k t) : d.chain.m i = e.chain.m k := by
  change d.arc i s = e.arc k t at hit
  change d.label i = e.label k
  unfold arc at hit
  unfold label
  by_cases hi : i < d.n <;> by_cases hk : k < e.n <;> simp only [hi,hk,if_true,if_false,
    Function.comp_apply] at hit ⊢
  · obtain ⟨x,y,h⟩ := a.1 _ _ hit
    exact ((d.tag i hi _ (d.mem i hi s) x).symm.trans h).trans (e.tag k hk _ (e.mem k hk t) y)
  · obtain ⟨x,h⟩ := a.2.1 _ _ hit
    exact (d.tag i hi _ (d.mem i hi s) x).symm.trans h
  · obtain ⟨y,h⟩ := a.2.2 _ _ hit
    exact h.symm.trans (e.tag k hk _ (e.mem k hk t) y)

end Partition

/-- No subdivision or equality of intersection degrees is assumed. -/
theorem common_section (d0 : D.p 0 = (0,0)) (d1 : D.p 1 = (0,1))
    (s0 : E.p 0 = (0,1)) (s1 : E.p 1 = (0,0))
    (h : D.ReadsInside E) (k : E.ReadsInside D) (a : D.Agrees E) :
    D.row = E.row := by
  obtain ⟨d⟩ := D.partition_exists
  obtain ⟨e⟩ := E.partition_exists
  refine compare_rows (d.cut e h) (e.cut d k) ?_ ?_ ?_ ?_
    (fun i _ j _ u v => d.matched e a i j u v)
  · change D.p (d.t (min 0 d.n)) = _
    rw [min_eq_left (Nat.zero_le _),d.start,d0]
  · change D.p (d.t (min (d.n+1) d.n)) = _
    rw [min_eq_right (Nat.le_succ _),d.stop,d1]
  · change E.p (e.t (min 0 e.n)) = _
    rw [min_eq_left (Nat.zero_le _),e.start,s0]
  · change E.p (e.t (min (e.n+1) e.n)) = _
    rw [min_eq_right (Nat.le_succ _),e.stop,s1]

end SectionData

namespace SectionData
variable (D E : SectionData)

/-- The marked application. On actual residual zeros read the same
clopen X-fiber using B as key. Complementary hits have zero charge.
The winding formula is required only on the complement of the other loop. -/
theorem geometric_compare (d0 : D.p 0 = (0,0)) (d1 : D.p 1 = (0,1))
    (s0 : E.p 0 = (0,1)) (s1 : E.p 1 = (0,0))
    (h : D.ReadsInside E) (k : E.ReadsInside D)
    (c : ℂ) (b : I → ℂ) (image : ∀ t, D.L.U t = predict c (b t))
    {K : Type*} [MetricSpace K] {f : K × I → ℝ} (cf : Continuous f)
    {U : Set (Zeros f)} (cl : IsClopen U) (base : ℂ → K)
    (diag : ∀ t, ∀ z : D.f (D.p t) = 0,
      D.j ⟨D.p t,z⟩ = DiagonalFibers.mass cf (base (b t)) U)
    (side : ∀ u, ∀ z : E.f (E.p u) = 0,
      E.j ⟨E.p u,z⟩ = degree cf (cl.continuous_indicator (DiagonalFibers.one_cont f))
        (fiber_cont (base (recover c (E.L.U u)))))
    (awayD : ∀ t, ∀ z : D.f (D.p t) = 0, D.L.U t ∈ range E.L.V → D.j ⟨D.p t,z⟩ = 0)
    (awayS : ∀ u, ∀ z : E.f (E.p u) = 0, E.L.U u ∈ range D.L.V → E.j ⟨E.p u,z⟩ = 0) :
    D.row = E.row := by
  have zd (t) (m : D.L.U t ∈ E.L.trace) : D.f (D.p t) = 0 := by
    by_contra ne
    exact (h t ne).1 m
  have zs (u) (m : E.L.U u ∈ D.L.trace) : E.f (E.p u) = 0 := by
    by_contra ne
    exact (k u ne).1 m
  apply common_section D E d0 d1 s0 s1 h k
  refine ⟨?_,?_,?_⟩
  · intro t u eq
    have a := zd t (eq.symm ▸ E.L.u u)
    have r := zs u (eq ▸ D.L.u t)
    have same := (same_triangle c (E.L.U u) (b t)).mp (eq.symm.trans (image t))
    exact ⟨a,r,by rw [diag t a,side u r,same,DiagonalFibers.mass_eq cf _ cl]⟩
  · intro t u eq
    have a := zd t (eq.symm ▸ E.L.v u)
    exact ⟨a,awayD t a ⟨u,eq.symm⟩⟩
  intro t u eq
  have r := zs u (eq ▸ D.L.v t)
  exact ⟨r,awayS u r ⟨t,eq⟩⟩

end SectionData
end SquarePeg.FoldTransport
