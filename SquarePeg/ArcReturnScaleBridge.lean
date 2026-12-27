import SquarePeg.ArcReturnGate

/-! The component may be taken in the closure of the strict hits on the
cut itself. Removing solutions that cannot be reached in this way matters. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {G : PairSpace → ℝ} {b : Bool} {t : ℝ}

def StrictHits (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (G : PairSpace → ℝ) :=
  {p : PairSpace | G p = 0 ∧ Directed b p ∧ 0 < fy γ ρ p ∧ 0 < fq γ ρ p}

theorem closed_hits (c : Continuous γ) (cr : Continuous ρ) (g : Gate b G) :
    closure (StrictHits γ ρ b G) ⊆ Patch γ ρ b G := by
  refine closure_minimal ?_ (g.compact c cr).isClosed
  rintro p ⟨e,d,u,v⟩
  obtain ⟨a,f⟩ := along_order d
  exact ⟨e,a.le,f.le,u.le,v.le⟩

theorem BalancedEnd.tight (h : BalancedEnd γ ρ b) (c : Continuous γ)
    (cr : Continuous ρ) (g : Gate b G) :
    AxisBridge (closure (StrictHits γ ρ b G)) (fy γ ρ) (fq γ ρ) := by
  apply axis_bridge isClosed_closure.isCompact (values_c c cr).1 (values_c c cr).2
    (fun p a => (closed_hits c cr g a).2.2.2)
  intro l cl
  obtain ⟨p,e,d,i⟩ := h l cl G g
  exact ⟨p,subset_closure (show p ∈ StrictHits γ ρ b G from ⟨e,d,i.1,i.2.1⟩),i.2.2.symm⟩

theorem tip_ident {z : Circle} (h : toward b z = 1) : z = cutVertex b := by
  have x : px z = px (cutVertex b) := by
    cases b <;> simp [toward,cutVertex,px] at h ⊢ <;> linarith
  have u : py (cutVertex b) = 0 := by cases b <;> simp [cutVertex,py]
  have v : py z = 0 := by
    have t := unit_eq z
    have l := unit_eq (cutVertex b)
    rw [x] at t
    rw [u] at l
    nlinarith
  exact Circle.ext (Complex.ext x (v.trans u.symm))

def LocalSize (γ : Circle → ℂ) (b : Bool) (t : ℝ) :=
  0 < t ∧ ∀ w, sizeAt b (γ w) ≤ t → 1/2 < toward b w

theorem local_sizes (s : SplitSlab γ) (c : Continuous γ)
    (inj : Function.Injective γ) (b : Bool) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → LocalSize γ b t := by
  obtain ⟨δ,p,a⟩ := near_cut c s inj b (by norm_num : (1:ℝ)/2 < 1)
  exact ⟨δ,p,fun t u v => ⟨u,fun w h => a w (h.trans v)⟩⟩

theorem LocalSize.gate (a : LocalSize γ b t) (s : SplitSlab γ) (c : Continuous γ) :
    Gate b (fun p => t - extent γ b p) := by
  refine ⟨continuous_const.sub (extent_c c b),?_,?_⟩
  · intro z h
    rw [tip_ident h]
    simpa [extent,(cut_value s b).1] using a.1
  intro p u
  obtain ⟨l,r⟩ := max_le_iff.mp (show extent γ b p ≤ t from sub_nonneg.mp u)
  exact ⟨a.2 _ l,a.2 _ r⟩

def ScaleFamily (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (t : ℝ) :=
  closure (StrictHits γ ρ b (fun p => t - extent γ b p))

theorem BalancedEnd.scales (h : BalancedEnd γ ρ b) (c : Continuous γ)
    (inj : Function.Injective γ) (cr : Continuous ρ) (s : SplitSlab γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
      AxisBridge (ScaleFamily γ ρ b t) (fy γ ρ) (fq γ ρ) := by
  obtain ⟨δ,u,a⟩ := local_sizes s c inj b
  exact ⟨δ,u,fun t p l => h.tight c cr ((a t p l).gate s c)⟩

theorem as_inner {p : PairSpace} (a : 0 < fy γ ρ p) (d : 0 < fq γ ρ p) :
    Inner ρ (fq γ ρ p / fy γ ρ p) (γ p.1) (γ p.2) :=
  ⟨a,d,(div_mul_cancel₀ _ a.ne').symm⟩

theorem at_extent (s : SplitSlab γ) (o : OpenSlab ρ) {p : PairSpace}
    (d : Directed b p) (a : 0 < fy γ ρ p) (e : 0 < fq γ ρ p) :
    extent γ b p = max (run b (γ p.1)) (run b (γ p.2)) := by
  have i := as_inner a e
  have u := narrow s o (show UsedNear γ ρ _ b p.1 from ⟨p,d,i,.inl rfl⟩)
  have v := narrow s o (show UsedNear γ ρ _ b p.2 from ⟨p,d,i,.inr rfl⟩)
  unfold extent sizeAt
  rw [max_eq_left u.le,max_eq_left v.le]

theorem AxisBridge.mono {X : Type*} [MetricSpace X] {K L : Set X} {f g : X → ℝ}
    (h : AxisBridge K f g) (a : K ⊆ L) : AxisBridge L f g := by
  obtain ⟨C,u,v,s,e⟩ := h
  exact ⟨C,u,v,s.trans a,e⟩

end SquarePeg.ArcReturn
