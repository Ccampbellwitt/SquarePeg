import SquarePeg.NestedSweep
import SquarePeg.LocalWall

/-!
# Direction continua between two prescribed walls

In a patch straddling a fixed parameter, the positions of both outer
vertices are continuous positive functions on the configuration space.
A simultaneous choice of two small thresholds separates the two size
faces. A cut can prescribe one vertex, or impose a further equality
between the walls via a sign test.
-/

noncomputable section
namespace SquarePeg.SweepWalls
open Set Real Exchange ChartBundle InvariantFour TurnLabels
  LongSweep ForceComponent DemandLevels PatchCompact LocalizedSweep
  NestedSweep LocalWall
open scoped unitInterval

variable {γ : ℝ → ℂ} {D : ChartData γ} {t r u v m M : ℝ} {q : Four}

/-- Every ordered parallelogram in the closed patch has the first
vertex strictly before t and the last vertex strictly after t. -/
def Across (γ : ℝ → ℂ) (t r : ℝ) : Prop :=
  ∀ a b d c : ℝ, t-r ≤ a → c ≤ t+r → a < b → b < d → d < c →
    γ b + γ c = γ a + γ d → a < t ∧ t < c

theorem across_of_projections
    {u v : ℂ}
    (hl : StrictMonoOn (fun s => (u * γ s).re) (Icc (t-r) t))
    (hr : StrictMonoOn (fun s => (v * γ s).re) (Icc t (t+r))) :
    Across γ t r := by
  intro a b d c ha hc hab hbd hdc hm
  constructor
  · by_contra! he
    have e := congrArg (fun z => (v * z).re) hm
    simp only [mul_add, Complex.add_re] at e
    have ab := hr ⟨he, by linarith⟩ ⟨by linarith, by linarith⟩ hab
    have dc := hr ⟨by linarith, by linarith⟩ ⟨by linarith, hc⟩ hdc
    exact (add_lt_add ab dc).ne e.symm
  · by_contra! he
    have e := congrArg (fun z => (u * z).re) hm
    simp only [mul_add, Complex.add_re] at e
    have ab := hl ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩ hab
    have dc := hl ⟨by linarith, by linarith⟩ ⟨by linarith, he⟩ hdc
    exact (add_lt_add ab dc).ne e.symm

def incoming (D : ChartData γ) (t : ℝ) (q : Four) :=
  gap D q.1.1 (γ t)

def outgoing (D : ChartData γ) (t : ℝ) (q : Four) :=
  gap D (γ t) q.2.2

theorem positions (ac : Across γ t r) (hq : q ∈ band D t r m M) :
    ∃ a b d c : ℝ, t-r ≤ a ∧ c ≤ t+r ∧ a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧
      a < t ∧ t < c ∧ γ b + γ c = γ a + γ d ∧ q = ((γ a,γ b),(γ d,γ c)) ∧
      incoming D t q = t-a ∧ outgoing D t q = c-t := by
  obtain ⟨⟨a,b,d,c,ha,hc,ab,bd,dc,ca,rfl⟩,⟨_,hm,_⟩,_⟩ := hq
  have e : γ b + γ c = γ a + γ d := by
    simp only [Midpoint] at hm
    linear_combination hm
  obtain ⟨l,k⟩ := ac a b d c ha hc ab bd dc e
  exact ⟨a,b,d,c,ha,hc,ab,bd,dc,ca,l,k,e,rfl,
    D.gap_eq l (k.trans ca),D.gap_eq k (ca.trans (add_lt_add_right l 1))⟩

theorem continuous_in (ac : Across γ t r) :
    ContinuousOn (incoming D t) (band D t r m M) := by
  apply continuous_gap D (continuous_fst.comp continuous_fst) continuous_const
  intro p hp
  obtain ⟨a,b,d,c,_,_,_,_,_,ca,l,k,_,rfl,_⟩ := positions ac hp
  exact ⟨mem_range_self _,mem_range_self _,D.inj a t l (k.trans ca)⟩

theorem continuous_out (ac : Across γ t r) :
    ContinuousOn (outgoing D t) (band D t r m M) := by
  apply continuous_gap D continuous_const (continuous_snd.comp continuous_snd)
  intro p hp
  obtain ⟨a,b,d,c,_,_,_,_,_,ca,l,k,_,rfl,_⟩ := positions ac hp
  exact ⟨mem_range_self _,mem_range_self _,D.inj t c k (ca.trans (add_lt_add_right l 1))⟩

theorem big (D : ChartData γ) (ac : Across γ t r) (hr : r < 1/4) (hM : 0 < M) :
    ∃ η > (0:ℝ), ∀ q ∈ band D t r M M, η ≤ incoming D t q ∧ η ≤ outgoing D t q := by
  let K := band D t r M M
  have ck : IsCompact K := PatchCompact.compact D hr hM
  by_cases h : K.Nonempty
  · have cs : ContinuousOn (fun q => min (incoming D t q) (outgoing D t q)) K :=
      continuousOn_iff_continuous_restrict.mpr
        ((continuousOn_iff_continuous_restrict.mp (continuous_in ac)).min
          (continuousOn_iff_continuous_restrict.mp (continuous_out ac)))
    obtain ⟨p,hp,e⟩ := ck.exists_isMinOn h cs
    refine ⟨min (incoming D t p) (outgoing D t p),?_,fun q hq => le_min_iff.mp (e hq)⟩
    obtain ⟨a,b,d,c,_,_,_,_,_,_,l,k,_,_,ex,ey⟩ := positions ac hp
    rw [ex,ey]
    exact lt_min (sub_pos.mpr l) (sub_pos.mpr k)
  exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩

theorem small (D : ChartData γ) (ac : Across γ t r) (hr : r < 1/4)
    {η : ℝ} (he : 0 < η) :
    ∃ ε > (0:ℝ), ∀ m M, ∀ q ∈ band D t r m M, PhysicalLevel.side q < ε →
      incoming D t q < η ∧ outgoing D t q < η := by
  let e := min η (1/2)
  have he' : e ≤ 1/2 := min_le_right _ _
  obtain ⟨ε,hε,far⟩ := ShortRectangles.gap_floor D
    (show 0 < e from lt_min he (by norm_num)) he'
  refine ⟨ε,hε,?_⟩
  intro m M p hp sz
  have hnear : ‖side (rot p)‖ < ε := hp.2.1.2.2.2.trans_lt sz
  obtain ⟨a,b,d,c,ha,hc,_,_,_,_,l,k,hm,rfl,ex,ey⟩ := positions ac hp
  have eq : side (rot ((γ a,γ b),(γ d,γ c))) = γ c - γ a := by
    simp only [side,rot]
    linear_combination -hm
  rw [eq] at hnear
  have span : c-a < e := lt_of_not_ge (fun ge =>
    (not_le.mpr hnear) (far a c ⟨ge,by linarith⟩))
  have h : e ≤ η := min_le_left _ _
  rw [ex,ey]
  constructor <;> linarith

/-- Both walls separate the small and large faces on this band. -/
def Walls (D : ChartData γ) (t r u v m M : ℝ) : Prop :=
  m ∈ Ioo (0:ℝ) M ∧ Forces (band D t r m M) (Demand D m M) ∧
  (∀ q ∈ band D t r m M, PhysicalLevel.side q = m →
    incoming D t q < t-u ∧ outgoing D t q < v-t) ∧
  (∀ q ∈ band D t r m M, PhysicalLevel.side q = M →
    t-u < incoming D t q ∧ v-t < outgoing D t q)

theorem walls (h : Site D t) (hr : 0 < r) (hr' : r < 1/4) (ac : Across γ t r) :
    ∃ M > (0:ℝ), ∃ η > (0:ℝ), ∀ u ∈ Ioo (t-η) t, ∀ v ∈ Ioo t (t+η),
      ∃ m, Walls D t r u v m M := by
  obtain ⟨M,hM,all⟩ := h r hr
  obtain ⟨η,hη,large⟩ := big D ac hr' hM
  refine ⟨M,hM,η,hη,?_⟩
  intro u hu v hv
  obtain ⟨ε,hε,tiny⟩ := small D ac hr'
    (lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hv.1))
  obtain ⟨m,hm,me⟩ := exists_between (lt_min hM hε)
  have mM := (lt_min_iff.mp me).1
  refine ⟨m,⟨hm,mM⟩,force_band (all m ⟨hm,mM⟩) mM.le,?_,?_⟩
  · intro q hq e
    obtain ⟨l,k⟩ := tiny m M q hq (e.trans_lt (lt_min_iff.mp me).2)
    exact ⟨(lt_min_iff.mp l).1,(lt_min_iff.mp k).2⟩
  · intro q hq e
    obtain ⟨l,k⟩ := large q ⟨hq.1,hq.2.1,e.ge,e.le⟩
    constructor <;> linarith [hu.1,hv.2]

/-- A continuum in the patch, passing every continuous direction test. -/
def Sweep (D : ChartData γ) (t r : ℝ) (S : Set Four) : Prop :=
  IsCompact S ∧ IsConnected S ∧
  (∀ q ∈ S, ClosedPatch γ t r q ∧ Allowed D q) ∧
  ∀ f : Four → I, Continuous f → ∃ q ∈ S, Shape D q (f q)

theorem cut (hr : r < 1/4) (h : Walls D t r u v m M)
    {s : Four → ℝ} (cs : ContinuousOn s (band D t r m M))
    (lo : ∀ p ∈ band D t r m M, PhysicalLevel.side p = m → s p ≤ 0)
    (hi : ∀ p ∈ band D t r m M, PhysicalLevel.side p = M → 0 ≤ s p) :
    ∃ S ⊆ band D t r m M, Sweep D t r S ∧ ∀ p ∈ S, s p = 0 := by
  obtain ⟨S,sk,ck,ks,eq,hit⟩ := DemandLevels.cut D
    (PatchCompact.compact D hr h.1.1) (fun _ hz => hz.2.1) h.2.1 cs lo hi
  exact ⟨S,sk,⟨ck,ks,fun _ hz => ⟨(sk hz).1,(sk hz).2.1⟩,hit⟩,eq⟩

/-- Two different continua are obtained. A joint prescription of both
vertices would require an additional argument. -/
theorem fixed_vertices (hr : r < 1/4) (ac : Across γ t r) (h : Walls D t r u v m M) :
    (∃ S, Sweep D t r S ∧ ∀ q ∈ S, q.1.1 = γ u) ∧
    (∃ S, Sweep D t r S ∧ ∀ q ∈ S, q.2.2 = γ v) := by
  constructor
  · obtain ⟨S,sk,sw,eq⟩ := cut hr h
      (s := fun q => incoming D t q - (t-u)) ((continuous_in ac).sub continuousOn_const)
      (fun _ hz e => sub_nonpos.mpr (h.2.2.1 _ hz e).1.le)
      (fun _ hz e => sub_nonneg.mpr (h.2.2.2 _ hz e).1.le)
    refine ⟨S,sw,?_⟩
    intro q hq
    obtain ⟨a,_,_,_,_,_,_,_,_,_,_,_,_,e,x,_⟩ := positions ac (sk hq)
    have au : a = u := by linarith only [x,sub_eq_zero.mp (eq q hq)]
    rw [e,au]
  · obtain ⟨S,sk,sw,eq⟩ := cut hr h
      (s := fun q => outgoing D t q - (v-t)) ((continuous_out ac).sub continuousOn_const)
      (fun _ hz e => sub_nonpos.mpr (h.2.2.1 _ hz e).2.le)
      (fun _ hz e => sub_nonneg.mpr (h.2.2.2 _ hz e).2.le)
    refine ⟨S,sw,?_⟩
    intro q hq
    obtain ⟨_,_,_,c,_,_,_,_,_,_,_,_,_,e,_,y⟩ := positions ac (sk hq)
    have cv : c = v := by linarith only [y,sub_eq_zero.mp (eq q hq)]
    rw [e,cv]

/-- Every compact connected sweep on a pair of mixed sides stays on
just one of the two sides. -/
theorem one_side {S : Set Four} {x y : Four → ℝ} (ks : IsConnected S)
    (cx : ContinuousOn x S) (mixed : ∀ p ∈ S, x p * y p < 0) :
    (∀ p ∈ S, x p < 0 ∧ 0 < y p) ∨ (∀ p ∈ S, 0 < x p ∧ y p < 0) := by
  by_cases h : ∃ p ∈ S, x p < 0
  · obtain ⟨p,hp,l⟩ := h
    left
    intro q hq
    rcases mul_neg_iff.mp (mixed q hq) with a|a
    · obtain ⟨z,hz,ez⟩ := ks.isPreconnected.intermediate_value hp hq cx
        (show 0 ∈ Icc (x p) (x q) from ⟨l.le,a.1.le⟩)
      have u := mixed z hz
      simp [ez] at u
    · exact a
  right
  intro q hq
  exact (mul_neg_iff.mp (mixed q hq)).resolve_right (fun a => h ⟨q,hq,a.1⟩)

/-- The outer vertex constraints are sign conditions on the two walls
only. The same mixed side of the pair works for all angle requests. -/
theorem mixed (hr : r < 1/4) (ac : Across γ t r) (h : Walls D t r u v m M)
    {f : Four → ℝ} (cf : ContinuousOn f (band D t r m M))
    (positive : ∀ q ∈ band D t r m M, incoming D t q = t-u → 0 < f q)
    (negative : ∀ q ∈ band D t r m M, outgoing D t q = v-t → f q < 0) :
    ∃ S ⊆ band D t r m M, Sweep D t r S ∧ (∀ q ∈ S, f q = 0) ∧
      ((∀ q ∈ S, incoming D t q < t-u ∧ v-t < outgoing D t q) ∨
       (∀ q ∈ S, t-u < incoming D t q ∧ outgoing D t q < v-t)) := by
  let x : Four → ℝ := fun p => incoming D t p - (t-u)
  let y : Four → ℝ := fun p => outgoing D t p - (v-t)
  have cx : ContinuousOn x (band D t r m M) := (continuous_in ac).sub continuousOn_const
  have cy : ContinuousOn y (band D t r m M) := (continuous_out ac).sub continuousOn_const
  have lo : ∀ p ∈ band D t r m M, PhysicalLevel.side p = m →
      TipWalls.separator x y f p ≤ 0 := by
    intro p hp eq
    have hx : x p ≤ 0 := sub_nonpos.mpr (h.2.2.1 p hp eq).1.le
    have hy : y p ≤ 0 := sub_nonpos.mpr (h.2.2.1 p hp eq).2.le
    exact max_le ((min_le_left _ _).trans hx)
      (max_le ((min_le_left _ _).trans hx) ((min_le_left _ _).trans hy))
  have hi : ∀ p ∈ band D t r m M, PhysicalLevel.side p = M →
      0 ≤ TipWalls.separator x y f p := by
    intro p hp eq
    have hx : 0 ≤ x p := sub_nonneg.mpr (h.2.2.2 p hp eq).1.le
    have hy : 0 ≤ y p := sub_nonneg.mpr (h.2.2.2 p hp eq).2.le
    exact (le_min hx hy).trans (le_max_left _ _)
  obtain ⟨S,sk,sw,eq⟩ := cut hr h (TipWalls.continuous_separator cx cy cf) lo hi
  have spec (p : Four) (hp : p ∈ S) : f p = 0 ∧ x p * y p < 0 :=
    (TipWalls.separator_zero (fun e => positive p (sk hp) (sub_eq_zero.mp e))
      (fun e => negative p (sk hp) (sub_eq_zero.mp e))).mp (eq p hp)
  refine ⟨S,sk,sw,fun p hp => (spec p hp).1,?_⟩
  simpa only [x,y,sub_neg,sub_pos] using one_side sw.2.1 (cx.mono sk)
    (y := y) (fun p hp => (spec p hp).2)

end SquarePeg.SweepWalls
end
