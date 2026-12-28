import SquarePeg.ArcReturnLocalConditions

/-! A single selected end has a reversal at every sufficiently small
horizontal distance. The arm can depend on the distance. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool} {m z : Circle}

def extent (γ : Circle → ℂ) (b : Bool) (p : Circle × Circle) : ℝ :=
  max (sizeAt b (γ p.1)) (sizeAt b (γ p.2))

theorem extent_c (c : Continuous γ) (b : Bool) : Continuous (extent γ b) :=
  (((size_c b).comp c).comp continuous_fst).max (((size_c b).comp c).comp continuous_snd)

theorem Reaches.scales (h : Reaches γ ρ 1 b m z) (c : Continuous γ)
    (inj : Function.Injective γ) (s : SplitSlab γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∃ p : Circle × Circle, Directed b p ∧ Inner ρ 1 (γ p.1) (γ p.2) ∧ extent γ b p = t := by
  let F := extent γ b
  have cf := extent_c c b
  have ez : z = cutVertex b := by
    have a : px z = px (cutVertex b) := by
      have r := h.end_value.trans (cut_value s b).2.symm
      cases b <;> simpa [toward] using r
    have u : py (cutVertex b) = 0 := by cases b <;> simp [cutVertex,py]
    have v : py z = 0 := by
      have t := unit_eq z
      have l := unit_eq (cutVertex b)
      rw [a] at t
      rw [u] at l
      nlinarith
    exact Circle.ext (Complex.ext a (v.trans u.symm))
  have end0 : F (z,z) = 0 := by simp [F,extent,ez,(cut_value s b).1]
  have large : 0 < F (m,rot m (1/2)) := by
    by_contra! small
    obtain ⟨l,r⟩ := max_le_iff.mp small
    have cut (w : Circle) (u : sizeAt b (γ w) ≤ 0) : w = cutVertex b :=
      run_zero s inj b (le_antisymm (max_le_iff.mp u).1 (run_nonneg s b w))
        (abs_nonpos_iff.mp (max_le_iff.mp u).2)
    exact rot_ne m (by constructor <;> norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)
      ((cut _ r).trans (cut _ l).symm)
  refine ⟨_,large,fun t tp tl => ?_⟩
  have high : Continuous fun x : Circle × Circle × Circle => F (x.1,rot x.1 (1/2)) :=
    cf.comp (continuous_fst.prodMk (rot_c continuous_fst continuous_const))
  have near : ∀ᶠ x : Circle × Circle × Circle in 𝓝 (m,z,z),
      F x.2 < t ∧ t < F (x.1,rot x.1 (1/2)) :=
    ((isOpen_lt (cf.comp continuous_snd) continuous_const).eventually_mem
      (show F (z,z) < t by rw [end0]; exact tp)).and
      ((isOpen_lt continuous_const high).eventually_mem tl)
  obtain ⟨a,v,r,K,ok,i,l,u,f⟩ := h.choose near
  obtain ⟨p,hp,e⟩ := ok.1.isPreconnected.intermediate_value l i cf.continuousOn
    (show t ∈ Icc (F (v,rot v r)) (F (a,rot a (1/2))) from ⟨u.le,f.le⟩)
  exact ⟨p,(ok.2 p hp).1,(ok.2 p hp).2.1,e⟩

/-- This time the farther point must lie on the exact vertical slice t. -/
def SliceRetreat (γ : Circle → ℂ) (b : Bool) (t : ℝ) :=
  ∃ (j : Bool) (l w : Circle), 0 < side b j l ∧ 0 < side b j w ∧
    run b (γ l) = t ∧ run b (γ w) + |(γ l).im| < t ∧
    |(γ l).im| < |(γ w).im| ∧ |(γ w).im| < t

theorem earlier_higher (c : Continuous γ) (cr : Continuous ρ)
    (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (o : OpenSlab ρ) {P L R T : ℂ} (a : Shift ρ b j P L R T)
    (later : run b L ≤ run b P) :
    ∃ W ∈ range γ, run b W + height b j P < run b P ∧
      height b j P < height b j W ∧ height b j W < run b P := by
  have low : height b j R < run b P := by linarith [a.yr,a.xt,a.low,run_in o a.tin b]
  let F := fun q : ℂ => (0 < ρ q ∧ height b j q < run b P)
  have op : IsOpen {q | F q} := (isOpen_lt continuous_const cr).inter
    (isOpen_lt (height_c b j) continuous_const)
  let g := fun x : ℝ => R + (x:ℂ)*Complex.I
  have cg : Continuous g := continuous_const.add
    ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
  have x : (0:ℝ) ∈ g ⁻¹' {q | F q} := by
    simpa [g] using And.intro a.rin low
  obtain ⟨δ,dp,d⟩ := Metric.isOpen_iff.mp (op.preimage cg) _ x
  let n := if b = j then δ/2 else -(δ/2)
  have mm : n ∈ Metric.ball (0:ℝ) δ := by
    change dist n 0 < δ
    rw [Real.dist_eq,sub_zero]
    unfold n
    split <;> rw [abs_lt] <;> constructor <;> linarith
  have xx : run b (g n) = run b R := by cases b <;> simp [g,run]
  have uy : height b j R < height b j (g n) := by
    cases b <;> cases j <;> simp [n,g,height] <;> linarith
  have v : F (g n) := d mm
  obtain ⟨W,w,wx,wy⟩ := horizontal_hit c pos bd v.1 b j
  exact ⟨W,w,by linarith [a.xr,a.low],by linarith [a.yr],by linarith [v.2]⟩

theorem slice_from_shift (c : Continuous γ) (cr : Continuous ρ)
    (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (s : SplitSlab γ) (o : OpenSlab ρ)
    {l : Circle} {L R T : ℂ} (sl : 0 < side b j l)
    (a : Shift ρ b j (γ l) L R T) (later : run b L ≤ run b (γ l)) :
    SliceRetreat γ b (run b (γ l)) := by
  obtain ⟨_,⟨w,rfl⟩,u,v,x⟩ := earlier_higher c cr pos bd o a later
  have p := a.high.trans_lt v
  have q : 0 < side b j w := lt_of_not_ge fun y => (not_le.mpr p) ((side_sign s b j w).2 y)
  refine ⟨j,l,w,sl,q,rfl,?_⟩
  rw [← side_abs b j (γ l),← side_abs b j (γ w),abs_of_nonneg a.high,abs_of_pos p]
  exact ⟨u,v,x⟩

theorem retreat_at_extent (c : Continuous γ) (cr : Continuous ρ)
    (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (s : SplitSlab γ) {p : Circle × Circle} (d : Directed b p)
    (i : Inner ρ 1 (γ p.1) (γ p.2)) :
    SliceRetreat γ b (extent γ b p) := by
  have o := open_slab c pos bd s
  have u := narrow s o (show UsedNear γ ρ 1 b p.1 from ⟨p,d,i,.inl rfl⟩)
  have v := narrow s o (show UsedNear γ ρ 1 b p.2 from ⟨p,d,i,.inr rfl⟩)
  obtain ⟨h,k⟩ := shift_pair s (a := p.1) (v := p.2) d i
  obtain ⟨l,r⟩ := along_order d
  unfold extent sizeAt
  rw [max_eq_left u.le,max_eq_left v.le]
  rcases le_total (run b (γ p.1)) (run b (γ p.2)) with e|e
  · rw [max_eq_right e]
    exact slice_from_shift (j := true) c cr pos bd s o (neg_pos.mpr r) h e
  rw [max_eq_left e]
  exact slice_from_shift (j := false) c cr pos bd s o l k e

def ClearScales (γ : Circle → ℂ) (b : Bool) :=
  ∀ δ : ℝ, 0 < δ → ∃ t : ℝ, 0 < t ∧ t < δ ∧ ¬SliceRetreat γ b t

theorem Reaches.obstructed (h : Reaches γ ρ 1 b m z) (c : Continuous γ)
    (inj : Function.Injective γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (s : SplitSlab γ) :
    ¬EndCondition γ b ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → SliceRetreat γ b t := by
  constructor
  · have o := open_slab c pos bd s
    have hd := toward_abs b _ (h.mid_off c inj cr bd miss s o)
    have use := fun (w : Circle) (n : py w ≠ 0) (a : |toward b m| < toward b w) => h.uses n a
    rintro (a|⟨j,r,p,n⟩)
    · obtain ⟨v,n,t,f⟩ := a _ hd
      exact (not_le.mpr (narrow s o (use v n t))) f
    exact n (forced_retreat c inj cr pos bd miss s hd use j p)
  obtain ⟨δ,hp,all⟩ := h.scales c inj s
  refine ⟨δ,hp,fun t tp tl => ?_⟩
  obtain ⟨p,d,i,rfl⟩ := all t tp tl
  exact retreat_at_extent c cr pos bd s d i

theorem square_of_split_scales (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : EndCondition γ true ∨ ClearScales γ true)
    (right : EndCondition γ false ∨ ClearScales γ false) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,m,z,h⟩ := reach c inj cr bd miss (wrap miss) one_pos s (open_slab c pos bd s)
  obtain ⟨no,δ,hp,all⟩ := h.obstructed c inj cr pos bd miss s
  have e : EndCondition γ b ∨ ClearScales γ b := by cases b <;> assumption
  obtain ⟨t,tp,tl,n⟩ := e.resolve_left no δ hp
  exact n (all t tp tl)

end SquarePeg.ArcReturn
