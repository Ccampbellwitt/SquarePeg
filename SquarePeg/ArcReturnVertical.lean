import SquarePeg.ArcReturnCommonProfile

/-! A choice of two records forces an exactly vertical pair arbitrarily
near the one end selected by the connected sweep. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool} {m z : Circle}

theorem small_run (c : Continuous γ) (s : SplitSlab γ) (b : Bool)
    {r : ℝ} (rp : 0 < r) :
    ∃ d : ℝ, d < 1 ∧ ∀ w, d < toward b w → run b (γ w) < r := by
  let K := {w | r ≤ run b (γ w)}
  have ck : IsCompact K := (isClosed_le continuous_const ((run_c b).comp c)).isCompact
  by_cases ne : K.Nonempty
  · obtain ⟨a,ha,top⟩ := ck.exists_isMaxOn ne (toward_c b).continuousOn
    have lt : toward b a < 1 := by
      by_cases u : py a = 0
      · have big := rp.trans_le (show r ≤ run b (γ a) from ha)
        rcases on_axis u with rfl|rfl <;> cases b <;>
          simp [toward,px,run,s.start,s.finish] at big ⊢
      exact (le_abs_self _).trans_lt (toward_abs _ _ u)
    exact ⟨_,lt,fun w h => lt_of_not_ge (fun f => (not_le.mpr h) (top f))⟩
  exact ⟨0,zero_lt_one,fun w _ => lt_of_not_ge (fun g => ne ⟨w,g⟩)⟩

theorem close_record (c : Continuous γ) (s : SplitSlab γ) (inj : Function.Injective γ)
    (b j : Bool) {d : ℝ} (hd : d < 1) :
    ∃ (w : Circle) (t : ℝ), 0 < side b j w ∧ d < toward b w ∧
      toward b w < 1 ∧ Record (range γ) b j t (γ w) := by
  obtain ⟨t,p,a⟩ := near_cut c s inj b hd
  obtain ⟨w,u,v,g⟩ := local_record c s b j p
  exact ⟨w,t,u,a w v,(le_abs_self _).trans_lt (toward_abs b _ (side_nonzero u)),g⟩

theorem record_cannot_lead (c : Continuous γ) (cr : Continuous ρ)
    (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (o : OpenSlab ρ)
    {P L R T : ℂ} {t : ℝ} (a : Shift ρ b j P L R T)
    (f : Record (range γ) b j t P) (later : run b L ≤ run b P) : False := by
  obtain ⟨W,w,x,y,z'⟩ := earlier_higher c cr pos bd o a later
  exact (not_le.mpr y) (f.2 W w (by linarith [f.1,a.high]) (z'.le.trans f.1))

theorem Reaches.switch (h : Reaches γ ρ 1 b m z) (c : Continuous γ)
    {l r : ℝ} (l0 : |toward b m| < l) (r0 : |toward b m| < r) (l1 : l < 1) (r1 : r < 1) :
    ∃ p : Circle × Circle, Directed b p ∧ Inner ρ 1 (γ p.1) (γ p.2) ∧
      ((min (toward b p.1 - l) (run b (γ p.1) - run b (γ p.2)) = 0) ∨
       (min (toward b p.2 - r) (run b (γ p.2) - run b (γ p.1)) = 0)) := by
  let F := fun p : Circle × Circle => min (toward b p.1 - l) (run b (γ p.1) - run b (γ p.2))
  let G := fun p : Circle × Circle => min (toward b p.2 - r) (run b (γ p.2) - run b (γ p.1))
  have e := (run_c b).comp c
  have cf : Continuous F := (((toward_c b).comp continuous_fst).sub continuous_const).min
    ((e.comp continuous_fst).sub (e.comp continuous_snd))
  have cg : Continuous G := (((toward_c b).comp continuous_snd).sub continuous_const).min
    ((e.comp continuous_snd).sub (e.comp continuous_fst))
  let A := fun p : Circle × Circle × Circle => |toward b p.1|
  let B := fun p : Circle × Circle × Circle => min (toward b p.2.1) (toward b p.2.2)
  have ca : Continuous A := ((toward_c b).comp continuous_fst).abs
  have cb : Continuous B :=
    ((toward_c b).comp (continuous_fst.comp continuous_snd)).min
      ((toward_c b).comp (continuous_snd.comp continuous_snd))
  have ev : ∀ᶠ p in 𝓝 (m,z,z), A p < min l r ∧ max l r < B p :=
    ((isOpen_lt ca continuous_const).eventually_mem (lt_min l0 r0)).and
      ((isOpen_lt continuous_const cb).eventually_mem (show max l r < B (m,z,z) by
        unfold B; simp only [h.end_value,min_self]; exact max_lt l1 r1))
  obtain ⟨a,v,u,K,ok,i,j,lo,hi⟩ := h.choose ev
  have am : toward b (rot a (1/2)) = -toward b a := by
    have b' : px (rot a (1/2)) = -px a := by rw [px,opposite,Complex.neg_re]; rfl
    unfold toward; rw [b']; split <;> rfl
  have ab : |toward b a| < min l r := lo
  obtain ⟨aa,bb⟩ := lt_min_iff.mp ab
  obtain ⟨cc,dd⟩ := lt_min_iff.mp (show max l r < min (toward b v) (toward b (rot v u)) from hi)
  have neg : max (F (a,rot a (1/2))) (G (a,rot a (1/2))) ≤ 0 := by
    apply max_le
    · exact min_le_of_left_le (sub_nonpos.mpr ((le_abs_self _).trans aa.le))
    · apply min_le_of_left_le
      change toward b (rot a (1/2)) - r ≤ 0
      rw [am]
      exact sub_nonpos.mpr ((neg_le_abs _).trans bb.le)
  have large : 0 ≤ max (F (v,rot v u)) (G (v,rot v u)) := by
    rcases le_total (run b (γ (rot v u))) (run b (γ v)) with x|x
    · exact le_max_of_le_left (le_min (sub_nonneg.mpr ((le_max_left _ _).trans cc.le))
        (sub_nonneg.mpr x))
    exact le_max_of_le_right (le_min (sub_nonneg.mpr ((le_max_right _ _).trans dd.le))
        (sub_nonneg.mpr x))
  obtain ⟨p,hp,eq⟩ := ok.1.isPreconnected.intermediate_value i j (cf.max cg).continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨neg,large⟩)
  refine ⟨p,(ok.2 p hp).1,(ok.2 p hp).2.1,?_⟩
  change max (F p) (G p) = 0 at eq
  rcases le_total (F p) (G p) with a|a
  · exact .inr ((max_eq_right a).symm.trans eq)
  exact .inl ((max_eq_left a).symm.trans eq)

def VerticalPair (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (r : ℝ) :=
  ∃ p : Circle × Circle, Directed b p ∧ Inner ρ 1 (γ p.1) (γ p.2) ∧
    run b (γ p.1) = run b (γ p.2) ∧ run b (γ p.1) < r

theorem Reaches.vertical (h : Reaches γ ρ 1 b m z) (c : Continuous γ)
    (inj : Function.Injective γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (s : SplitSlab γ)
    {r : ℝ} (rp : 0 < r) : VerticalPair γ ρ b r := by
  have o := open_slab c pos bd s
  obtain ⟨d,hd,sm⟩ := small_run c s b rp
  have e := max_lt hd (toward_abs b _ (h.mid_off c inj cr bd miss s o))
  obtain ⟨u,t,su,lu,hu,bu⟩ := close_record c s inj b false e
  obtain ⟨v,w,sv,lv,hv,bv⟩ := close_record c s inj b true e
  obtain ⟨p,i,k,eq⟩ := h.switch c ((le_max_right _ _).trans_lt lu)
    ((le_max_right _ _).trans_lt lv) hu hv
  have l := (le_max_left _ _).trans_lt lu
  have g := (le_max_left _ _).trans_lt lv
  obtain ⟨a,f⟩ := along_order i
  obtain ⟨y,q⟩ := shift_pair s (a := p.1) (v := p.2) i k
  refine ⟨p,i,k,?_⟩
  rcases eq with eq|eq
  · have tp := le_min_iff.mp (le_of_eq eq.symm)
    have lead := sub_nonneg.mp tp.2
    have off : toward b u < toward b p.1 := by
      refine lt_of_le_of_ne (sub_nonneg.mp tp.1) ?_
      intro he
      have id := across_eq he (.inl ⟨su,a⟩)
      rw [id] at bu
      exact record_cannot_lead c cr pos bd o q bu lead
    have v1 : run b (γ p.1) = run b (γ p.2) := by
      by_contra n
      have z1 := lt_of_le_of_ne lead (Ne.symm n)
      exact (lt_irrefl (0:ℝ)) ((lt_min (sub_pos.mpr off) (sub_pos.mpr z1)).trans_le eq.le)
    exact ⟨v1,sm _ (l.trans off)⟩
  have tp := le_min_iff.mp (le_of_eq eq.symm)
  have lead := sub_nonneg.mp tp.2
  have off : toward b v < toward b p.2 := by
    refine lt_of_le_of_ne (sub_nonneg.mp tp.1) ?_
    intro he
    have id := across_eq he (.inr ⟨neg_pos.mp sv,f⟩)
    rw [id] at bv
    exact record_cannot_lead c cr pos bd o y bv lead
  have v1 : run b (γ p.1) = run b (γ p.2) := by
    by_contra n
    have z1 := lt_of_le_of_ne lead n
    exact (lt_irrefl (0:ℝ)) ((lt_min (sub_pos.mpr off) (sub_pos.mpr z1)).trans_le eq.le)
  exact ⟨v1,v1.trans_lt (sm _ (g.trans off))⟩

def LocalTest (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) :=
  EndCondition γ b ∨ ClearScales γ b ∨ ∃ r : ℝ, 0 < r ∧ ¬VerticalPair γ ρ b r

theorem square_of_split_tests (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (left : LocalTest γ ρ true) (right : LocalTest γ ρ false) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,m,z,h⟩ := reach c inj cr bd miss (wrap miss) one_pos s (open_slab c pos bd s)
  obtain ⟨no,δ,hp,all⟩ := h.obstructed c inj cr pos bd miss s
  have e : LocalTest γ ρ b := by cases b <;> assumption
  rcases e with a|u|⟨r,p,n⟩
  · exact no a
  · obtain ⟨t,tp,tl,n⟩ := u δ hp
    exact n (all t tp tl)
  exact n (h.vertical c inj cr pos bd miss s p)
end SquarePeg.ArcReturn
