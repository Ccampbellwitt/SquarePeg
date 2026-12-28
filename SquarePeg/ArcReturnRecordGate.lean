import SquarePeg.ArcReturnScaleBridge

/-! With two height records, a separator has no admissible points except
on its vertical part between the two record parameters. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b : Bool} {t : ℝ} {u v : Circle}

def balance (A B d : ℝ) := max (min A B) (max (min A d) (min B (-d)))

theorem balance_cases {A B d : ℝ} (h : 0 ≤ balance A B d) :
    (0 ≤ A ∧ 0 ≤ d) ∨ (0 ≤ B ∧ d ≤ 0) := by
  unfold balance at h
  simp only [le_max_iff,le_min_iff,neg_nonneg] at h
  rcases h with g|g
  · rcases le_total 0 d with a|a
    · exact .inl ⟨g.1,a⟩
    exact .inr ⟨g.2,a⟩
  exact g

theorem balance_zero {A B d : ℝ} (h : balance A B d = 0)
    (u : 0 ≤ d → A ≠ 0) (v : d ≤ 0 → B ≠ 0) :
    d = 0 ∧ ((0 < A ∧ B < 0) ∨ (0 < B ∧ A < 0)) := by
  have n := balance_cases h.ge
  have m := h.le
  unfold balance at m
  simp only [max_le_iff,min_le_iff,neg_nonpos] at m
  rcases n with ⟨a,g⟩|⟨a,g⟩
  · have x := lt_of_le_of_ne a (u g).symm
    have l := m.2.1.resolve_left (not_le.mpr x)
    exact ⟨le_antisymm l g,.inl ⟨x,lt_of_le_of_ne (m.1.resolve_left (not_le.mpr x)) (v l)⟩⟩
  have x := lt_of_le_of_ne a (v g).symm
  have l := m.2.2.resolve_left (not_le.mpr x)
  exact ⟨le_antisymm g l,.inr ⟨x,lt_of_le_of_ne (m.1.resolve_right (not_le.mpr x)) (u l)⟩⟩

def crossRecord (γ : Circle → ℂ) (b : Bool) (t : ℝ) (u v : Circle) (p : PairSpace) :=
  min (t - extent γ b p)
    (balance (toward b p.1 - toward b u) (toward b p.2 - toward b v)
      (run b (γ p.1) - run b (γ p.2)))

structure Records (γ : Circle → ℂ) (b : Bool) (t : ℝ) (u v : Circle) : Prop where
  zone : LocalSize γ b t
  lo : 0 < across b u
  hi : across b v < 0
  ul : toward b u < 1
  vl : toward b v < 1
  one : ∃ x, Record (range γ) b false x (γ u)
  two : ∃ x, Record (range γ) b true x (γ v)
  small : ∀ w, toward b u ≤ toward b w ∨ toward b v ≤ toward b w → run b (γ w) < t

theorem pick_records (c : Continuous γ) (inj : Function.Injective γ) (s : SplitSlab γ)
    (h : LocalSize γ b t) : ∃ u v, Records γ b t u v := by
  obtain ⟨d,hd,sm⟩ := small_run c s b h.1
  obtain ⟨u,x,a,f,e,r⟩ := close_record c s inj b false hd
  obtain ⟨v,y,g,i,j,w⟩ := close_record c s inj b true hd
  exact ⟨u,v,h,a,neg_pos.mp g,e,j,⟨x,r⟩,⟨y,w⟩,
    fun p k => sm p (k.elim (fun z => f.trans_le z) (fun z => i.trans_le z))⟩

theorem Records.gate (h : Records γ b t u v) (c : Continuous γ) (s : SplitSlab γ) :
    Gate b (crossRecord γ b t u v) := by
  have g := h.zone.gate s c
  have ca := ((toward_c b).comp (continuous_fst (Y := Circle))).sub
    (continuous_const (y := toward b u))
  have cb := ((toward_c b).comp (continuous_snd (X := Circle))).sub
    (continuous_const (y := toward b v))
  have cr := (run_c b).comp c
  have cd := (cr.comp continuous_fst).sub (cr.comp continuous_snd)
  refine ⟨g.cont.min ((ca.min cb).max ((ca.min cd).max (cb.min cd.neg))),?_,
    fun p a => g.small p (le_min_iff.mp a).1⟩
  intro z hz
  apply lt_min (g.tip z hz)
  apply lt_max_of_lt_left
  exact lt_min (sub_pos.mpr (hz.symm ▸ h.ul)) (sub_pos.mpr (hz.symm ▸ h.vl))

def BetweenRecords (b : Bool) (u v : Circle) (p : PairSpace) :=
  (toward b u < toward b p.1 ∧ toward b p.2 < toward b v) ∨
  (toward b v < toward b p.2 ∧ toward b p.1 < toward b u)

theorem Records.aligned (h : Records γ b t u v)
    (c : Continuous γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ)
    {p : PairSpace} (w : p ∈ StrictHits γ ρ b (crossRecord γ b t u v)) :
    run b (γ p.1) = run b (γ p.2) ∧ run b (γ p.1) < t ∧ BetweenRecords b u v p := by
  obtain ⟨e,d,y,q⟩ := w
  have o := open_slab c pos bd s
  have f := at_extent s o d y q
  unfold crossRecord at e
  have a := (le_min_iff.mp e.ge).2
  have sm : extent γ b p < t := by
    rw [f]
    rcases balance_cases a with ⟨l,r⟩|⟨l,r⟩
    · rw [max_eq_left (sub_nonneg.mp r)]
      exact h.small _ (.inl (sub_nonneg.mp l))
    rw [max_eq_right (sub_nonpos.mp r)]
    exact h.small _ (.inr (sub_nonneg.mp l))
  have z := le_antisymm ((min_le_iff.mp e.le).resolve_left (not_le.mpr (sub_pos.mpr sm))) a
  obtain ⟨g,k⟩ := along_order d
  obtain ⟨j,i⟩ := shift_pair s (a := p.1) (v := p.2) d (as_inner y q)
  have left : 0 ≤ run b (γ p.1) - run b (γ p.2) → toward b p.1 - toward b u ≠ 0 := by
    intro le eq
    have id := across_eq (sub_eq_zero.mp eq) (.inl ⟨g,h.lo⟩)
    obtain ⟨_,best⟩ := h.one
    rw [← id] at best
    exact record_cannot_lead c cr pos bd o i best (sub_nonneg.mp le)
  have right : run b (γ p.1) - run b (γ p.2) ≤ 0 → toward b p.2 - toward b v ≠ 0 := by
    intro le eq
    have id := across_eq (sub_eq_zero.mp eq) (.inr ⟨k,h.hi⟩)
    obtain ⟨_,best⟩ := h.two
    rw [← id] at best
    exact record_cannot_lead c cr pos bd o j best (sub_nonpos.mp le)
  obtain ⟨eq,m⟩ := balance_zero z left right
  rw [f] at sm
  exact ⟨sub_eq_zero.mp eq,(max_lt_iff.mp sm).1,
    m.imp (fun x => ⟨sub_pos.mp x.1,sub_neg.mp x.2⟩)
      (fun x => ⟨sub_pos.mp x.1,sub_neg.mp x.2⟩)⟩
end SquarePeg.ArcReturn
