import SquarePeg.ArcReturnRecordGate

/-! Two opposite three-corner contacts in a common compact connected set of
vertical placements. Its extent is bounded away from zero. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b : Bool} {t : ℝ} {u v : Circle}

def VerticalSet (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (t : ℝ) (u v : Circle) :=
  {p : PairSpace | Directed b p ∧ run b (γ p.1) = run b (γ p.2) ∧
    run b (γ p.1) < t ∧ BetweenRecords b u v p ∧ 0 < fy γ ρ p ∧ 0 < fq γ ρ p}

def ContactArc (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (t : ℝ) (u v : Circle) :=
  ∃ ε : ℝ, 0 < ε ∧ AxisBridge
    (closure (VerticalSet γ ρ b t u v) ∩ {p | ε ≤ extent γ b p}) (fy γ ρ) (fq γ ρ)

theorem extent_pos (s : SplitSlab γ) (inj : Function.Injective γ) {p : PairSpace}
    (d : p.1 ≠ p.2) (b : Bool) : 0 < extent γ b p := by
  by_contra! h
  obtain ⟨l,r⟩ := max_le_iff.mp h
  have cut (w : Circle) (u : sizeAt b (γ w) ≤ 0) : w = cutVertex b :=
    run_zero s inj b (le_antisymm (max_le_iff.mp u).1 (run_nonneg s b w))
      (abs_nonpos_iff.mp (max_le_iff.mp u).2)
  exact d ((cut _ l).trans (cut _ r).symm)

theorem BalancedEnd.contacts (h : BalancedEnd γ ρ b) (c : Continuous γ)
    (inj : Function.Injective γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (s : SplitSlab γ)
    (r : Records γ b t u v) : ContactArc γ ρ b t u v := by
  let G := crossRecord γ b t u v
  have g : Gate b G := r.gate c s
  obtain ⟨C,k,n,sub,y,q⟩ := h.tight c cr g
  obtain ⟨p,hp,mi⟩ := k.exists_isMinOn n.nonempty (extent_c c b).continuousOn
  have good := g.distinct (closed_hits c cr g (sub hp))
  have cover : StrictHits γ ρ b G ⊆ VerticalSet γ ρ b t u v := by
    intro a ha
    obtain ⟨e,d,j⟩ := r.aligned c cr pos bd s ha
    exact ⟨ha.2.1,e,d,j,ha.2.2⟩
  exact ⟨_,extent_pos s inj good b,C,k,n,
    fun _ w => ⟨closure_mono cover (sub w),mi w⟩,y,q⟩

def ContactRequirement (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) :=
  ∀ t u v, Records γ b t u v → ContactArc γ ρ b t u v

theorem ContactArc.obstructions (a : ContactArc γ ρ b t u v) (c : Continuous γ)
    (cr : Continuous ρ) (s : SplitSlab γ) (o : OpenSlab ρ) (inj : Function.Injective γ)
    (rsv : Records γ b t u v)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    ∃ C : Set PairSpace, IsCompact C ∧ IsConnected C ∧
    C ⊆ closure (VerticalSet γ ρ b t u v) ∧
    (∀ p ∈ C, 0 < run b (γ p.1) ∧ run b (γ p.1) ≤ t ∧
      run b (γ p.1) = run b (γ p.2) ∧ 0 ≤ fy γ ρ p ∧ 0 ≤ fq γ ρ p ∧
      0 < fy γ ρ p + fq γ ρ p) ∧
    (∃ p ∈ C, fy γ ρ p = 0) ∧ (∃ p ∈ C, fq γ ρ p = 0) := by
  obtain ⟨ε,ep,C,k,n,sub,y,q⟩ := a
  let A := fun p : PairSpace => run b (γ p.1)
  let B := fun p : PairSpace => run b (γ p.2)
  have ca : Continuous A := (run_c b).comp (c.comp continuous_fst)
  have cb : Continuous B := (run_c b).comp (c.comp continuous_snd)
  let K := {p : PairSpace | extent γ b p = A p ∧ A p ≤ t ∧ A p = B p ∧
    0 ≤ fy γ ρ p ∧ 0 ≤ fq γ ρ p}
  have cl : IsClosed K := (isClosed_eq (extent_c c b) ca).inter
    ((isClosed_le ca continuous_const).inter ((isClosed_eq ca cb).inter
      ((isClosed_le continuous_const (values_c c cr).1).inter
        (isClosed_le continuous_const (values_c c cr).2))))
  have ks : closure (VerticalSet γ ρ b t u v) ⊆ K := by
    apply closure_minimal _ cl
    rintro p ⟨d,e,r,_,f,g⟩
    exact ⟨(at_extent s o d f g).trans (max_eq_left e.ge),r.le,e,f.le,g.le⟩
  refine ⟨C,k,n,fun _ h => (sub h).1,?_,y,q⟩
  intro p hp
  obtain ⟨a1,a2⟩ := sub hp
  obtain ⟨e,r,z,u1,u2⟩ := ks a1
  have l := ep.trans_le (show ε ≤ extent γ b p from a2)
  refine ⟨l.trans_eq e,r,z,u1,u2,?_⟩
  have ne : γ p.1 ≠ γ p.2 := by
    intro eq
    have sub0 : closure (VerticalSet γ ρ b t u v) ⊆
        {p : PairSpace | 0 ≤ across b p.1 ∧ across b p.2 ≤ 0} := by
      apply closure_minimal _ ((isClosed_le continuous_const ((across_c b).comp continuous_fst)).inter
        (isClosed_le ((across_c b).comp continuous_snd) continuous_const))
      intro w hw
      obtain ⟨m,j⟩ := along_order hw.1
      exact ⟨m.le,j.le⟩
    obtain ⟨m,j⟩ := sub0 a1
    have et := inj eq
    rw [← et] at j
    have zero : py p.1 = 0 := by
      have n0 := le_antisymm j m
      cases b <;> simpa [across] using n0
    have sml := (max_le_iff.mp (show extent γ b p ≤ t from e.trans_le r)).1
    have high := rsv.zone.2 p.1 sml
    have val : toward b p.1 = 1 := by
      have ux := unit_eq p.1
      rw [zero] at ux
      cases b <;> simp [toward] at high ⊢ <;> nlinarith
    have h0 := (cut_value s b).1
    rw [← tip_ident val] at h0
    unfold extent at l
    rw [← et,max_self,h0] at l
    exact (lt_irrefl _ l)
  by_contra! bad
  have i : fy γ ρ p = 0 := by linarith
  have j : fq γ ρ p = 0 := by linarith
  exact miss (exact_corner (mem_range_self _) (mem_range_self _) ne.symm
    ((bd _).mp i) ((bd _).mp j))

end SquarePeg.ArcReturn
