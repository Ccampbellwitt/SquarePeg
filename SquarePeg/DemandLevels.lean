import SquarePeg.LongSweep
import SquarePeg.ForceComponent

/-! Compact connected localization with one or both targets variable. -/

noncomputable section
namespace SquarePeg.DemandLevels
open Set ChartBundle InvariantFour LongSweep ForceComponent CornerShape PhysicalLevel
open scoped unitInterval

variable {γ : ℝ → ℂ}

theorem shape_closed (D : ChartData γ) {K : Set Four} (ck : IsCompact K)
    (ok : ∀ q ∈ K, Allowed D q) {f : Four → I} (cf : Continuous f) :
    IsClosed {q ∈ K | Shape D q (f q)} := by
  have c : ContinuousOn (corner D) K := (continuous_corner D).mono (fun q h => (ok q h).1)
  exact ck.isClosed.isClosed_eq c ((Complex.continuous_ofReal.comp_continuousOn c.norm).mul
    (continuous_ray.comp cf).continuousOn)

theorem size_closed {K : Set Four} {m M : ℝ} (ck : IsCompact K)
    {g : Four → I} (cg : Continuous g) :
    IsClosed {q ∈ K | side q = level m M (g q)} := by
  have cs : Continuous side := by unfold side; fun_prop
  have cl : Continuous (level m M) := by unfold level; fun_prop
  exact ck.isClosed.isClosed_eq cs.continuousOn (cl.comp cg).continuousOn

theorem closed (D : ChartData γ) {K : Set Four} {m M : ℝ}
    (ck : IsCompact K) (ok : ∀ q ∈ K, Allowed D q) :
    ∀ f g : Four → I, Continuous f → Continuous g →
      IsClosed {q ∈ K | Demand D m M q (f q) (g q)} := by
  intro f g cf cg
  have c := (shape_closed D ck ok cf).inter (size_closed (m := m) (M := M) ck cg)
  convert c using 1
  ext
  simp only [Demand,mem_setOf_eq,mem_inter_iff]
  tauto

theorem connected (D : ChartData γ) {K : Set Four} {m M : ℝ}
    (ck : IsCompact K) (ok : ∀ q ∈ K, Allowed D q) (h : Forces K (Demand D m M)) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ Forces S (Demand D m M) :=
  component ck (closed D ck ok) h

private theorem level_mem {m M r : ℝ} (hm : m < M) (hr : r ∈ Icc m M) :
    (r-m)/(M-m) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hm.le),
    (div_le_one (sub_pos.mpr hm)).mpr (sub_le_sub_right hr.2 m)⟩

theorem shrink {D : ChartData γ} {S : Set Four} {m M r : ℝ}
    (h : Forces S (Demand D m M)) (hm : m < M) (hr : r ∈ Icc m M) :
    Forces S (Demand D r M) := by
  intro f g cf cg
  have range' (q : Four) : level r M (g q) ∈ Icc m M := by
    unfold level
    have hp := sub_nonneg.mpr hr.2
    exact ⟨hr.1.trans (le_add_of_nonneg_right (mul_nonneg hp (g q).property.1)),
      by linarith [mul_le_of_le_one_right hp (g q).property.2]⟩
  let u : Four → I := fun q => ⟨_,level_mem hm (range' q)⟩
  have cu : Continuous u := by
    have cl : Continuous (level r M) := by unfold level; fun_prop
    exact (((cl.comp cg).sub continuous_const).div_const _).subtype_mk _
  obtain ⟨q,hq,hf,he⟩ := h f u cf cu
  refine ⟨q,hq,hf,he.trans ?_⟩
  change m + (M-m)*((level r M (g q)-m)/(M-m)) = _
  rw [mul_div_cancel₀ _ (sub_pos.mpr hm).ne',add_sub_cancel]

theorem slice (D : ChartData γ) {K : Set Four} {m M : ℝ}
    (ck : IsCompact K) (ok : ∀ q ∈ K, Allowed D q) (h : Forces K (Demand D m M))
    {f : Four → I} (cf : Continuous f) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ (∀ q ∈ S, Shape D q (f q)) ∧
      (∃ q ∈ S, side q = m) ∧ (∃ q ∈ S, side q = M) := by
  let L := {q ∈ K | Shape D q (f q)}
  have cl : IsCompact L := ck.of_isClosed_subset (shape_closed D ck ok cf) (fun _ hq => hq.1)
  have hl : Forces L (fun q _ u => side q = level m M u) := by
    intro _ g _ cg
    obtain ⟨q,hq,hf,he⟩ := h f g cf cg
    exact ⟨q,⟨hq,hf⟩,he⟩
  obtain ⟨S,ss,ks,con,fs⟩ := component cl
    (fun _ _ _ cg => size_closed (m := m) (M := M) cl cg) hl
  obtain ⟨p,hp,ep⟩ := fs (fun _ => 0) (fun _ => 0) continuous_const continuous_const
  obtain ⟨q,hq,eq⟩ := fs (fun _ => 0) (fun _ => 1) continuous_const continuous_const
  exact ⟨S,fun _ hz => (ss hz).1,ks,con,fun _ hz => (ss hz).2,
    ⟨p,hp,by simpa [level] using ep⟩,⟨q,hq,by simpa [level] using eq⟩⟩

/-- A continuous separator of the two size faces has a connected zero
set subset retaining the full shape test, even for moving directions. -/
theorem cut (D : ChartData γ) {K : Set Four} {m M : ℝ}
    (ck : IsCompact K) (ok : ∀ q ∈ K, Allowed D q) (h : Forces K (Demand D m M))
    {s : Four → ℝ} (cs : ContinuousOn s K)
    (lo : ∀ q ∈ K, side q = m → s q ≤ 0) (hi : ∀ q ∈ K, side q = M → 0 ≤ s q) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ (∀ q ∈ S, s q = 0) ∧
      ∀ f : Four → I, Continuous f → ∃ q ∈ S, Shape D q (f q) := by
  let L := {q ∈ K | s q = 0}
  have cl : IsCompact L := ck.of_isClosed_subset
    (ck.isClosed.isClosed_eq cs continuousOn_const) (fun _ hq => hq.1)
  have hl : Forces L (fun q t _ => Shape D q t) := by
    intro f _ cf _
    obtain ⟨T,sub,_,con,sh,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := slice D ck ok h cf
    obtain ⟨q,hq,eq⟩ := con.isPreconnected.intermediate_value ha hb (cs.mono sub)
      (show 0 ∈ Icc (s a) (s b) from ⟨lo a (sub ha) ea,hi b (sub hb) eb⟩)
    exact ⟨q,⟨sub hq,eq⟩,sh q hq⟩
  obtain ⟨S,ss,ks,con,fs⟩ := component cl
    (fun _ _ cf _ => shape_closed D cl (fun q hq => ok q hq.1) cf) hl
  exact ⟨S,fun _ hq => (ss hq).1,ks,con,fun _ hq => (ss hq).2,
    fun f cf => fs f (fun _ => 0) cf continuous_const⟩

theorem fixed (D : ChartData γ) {K : Set Four} {m M r : ℝ}
    (ck : IsCompact K) (ok : ∀ q ∈ K, Allowed D q) (h : Forces K (Demand D m M))
    (hr : r ∈ Icc m M) :
    ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧ (∀ q ∈ S, side q = r) ∧
      ∀ f : Four → I, Continuous f → ∃ q ∈ S, Shape D q (f q) := by
  have cs : Continuous side := by unfold side; fun_prop
  obtain ⟨S,ss,cs',ks,zero,passes⟩ := cut D ck ok h
    (s := fun q => side q - r) (cs.sub continuous_const).continuousOn
    (fun q _ e => sub_nonpos.mpr (e.trans_le hr.1))
    (fun q _ e => sub_nonneg.mpr (hr.2.trans_eq e.symm))
  exact ⟨S,ss,cs',ks,fun q hq => sub_eq_zero.mp (zero q hq),passes⟩

end SquarePeg.DemandLevels
end
