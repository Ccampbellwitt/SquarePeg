import SquarePeg.LocalizedSweep
import SquarePeg.PatchCompact
import SquarePeg.CompactAnchor

/-!
# One common top configuration as the lower scale tends to zero

All positive size bands in a sufficiently small closed parameter patch
are compact. A common point of the upper face can be chosen so that
its components in *all* these bands answer the full set of tests.
As the lower limit decreases, these components are nested.
-/

noncomputable section
namespace SquarePeg.NestedSweep
open Set Real Exchange ChartBundle InvariantFour LongSweep ForceComponent
  PhysicalLevel DemandLevels PatchCompact LocalizedSweep
open scoped unitInterval

variable {γ : ℝ → ℂ} {D : ChartData γ} {t r m M : ℝ} {q : Four}

def band (D : ChartData γ) (t r m M : ℝ) :=
  {q : Four | ClosedPatch γ t r q ∧ Allowed D q ∧ side q ∈ Icc m M}

theorem smaller {n : ℝ} (h : m ≤ n) : band D t r n M ⊆ band D t r m M :=
  fun _ hq => ⟨hq.1,hq.2.1,h.trans hq.2.2.1,hq.2.2.2⟩

theorem in_band (hm : m ≤ M) {u v : I} (h : Demand D m M q u v) :
    side q ∈ Icc m M := by
  rw [h.2]
  unfold LongSweep.level
  exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hm) v.2.1),
    by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hm) v.2.2]⟩

theorem force_band (h : LocalizedSweep.Family D t r m M) (hm : m ≤ M) :
    Forces (band D t r m M) (Demand D m M) := by
  obtain ⟨S,_,_,ok,h⟩ := h
  intro f g cf cg
  obtain ⟨z,hz,e⟩ := h f g cf cg
  exact ⟨z,⟨of_patch (ok z hz).2,(ok z hz).1,in_band hm e⟩,e⟩

theorem compact_component {X : Type*} [MetricSpace X] {K : Set X} {x : X}
    (ck : IsCompact K) (hx : x ∈ K) : IsCompact (connectedComponentIn K x) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- Every angle may be specified on the common top configuration. -/
theorem anchor (hr : r < 1/4) (hM : 0 < M)
    (h : ∀ m ∈ Ioo (0:ℝ) M, LocalizedSweep.Family D t r m M)
    {f : Four → I} (cf : Continuous f) :
    ∃ x ∈ band D t r M M, Shape D x (f x) ∧
      ∀ m ∈ Ioo (0:ℝ) M, Forces (connectedComponentIn (band D t r m M) x) (Demand D m M) := by
  let K := fun m => band D t r m M
  let T := {x ∈ K M | Shape D x (f x)}
  have ck (m) (hm : 0 < m) : IsCompact (K m) := PatchCompact.compact D hr hm
  have ct : IsCompact T := (ck M hM).of_isClosed_subset
    (shape_closed D (ck M hM) (fun _ hq => hq.2.1) cf) (fun _ hq => hq.1)
  have anti : AntitoneOn K (Ioo 0 M) := fun _ _ _ _ e => smaller e
  have hk (m) (hm : m ∈ Ioo (0:ℝ) M) := force_band (h m hm) hm.2.le
  have transfer : ∀ m ∈ Ioo (0:ℝ) M, ∀ n ∈ Ioo (0:ℝ) M, m ≤ n →
      ∀ S ⊆ K m, Forces S (Demand D m M) → Forces (S ∩ K n) (Demand D n M) := by
    intro m hm n hn mn S sk fs u v cu cv
    obtain ⟨z,hz,e⟩ := shrink fs hm.2 ⟨mn,hn.2.le⟩ u v cu cv
    exact ⟨z,⟨hz,(sk hz).1,(sk hz).2.1,in_band hn.2.le e⟩,e⟩
  have hits : ∀ m ∈ Ioo (0:ℝ) M, ∀ S ⊆ K m, IsCompact S → IsConnected S →
      Forces S (Demand D m M) → (S ∩ T).Nonempty := by
    intro m _ S sk _ _ fs
    obtain ⟨z,hz,e,s⟩ := fs f (fun _ => 1) cf continuous_const
    have hM' : side z = M := by simpa [level] using s
    exact ⟨z,hz,⟨(sk hz).1,(sk hz).2.1,hM'.ge,hM'.le⟩,e⟩
  obtain ⟨x,⟨xt,xf⟩,hx⟩ := CompactAnchor.anchor (K := K) (R := fun m => Demand D m M)
    hM ct anti (fun m hm => ck m hm.1)
    (fun m hm => DemandLevels.closed D (ck m hm.1) (fun _ hq => hq.2.1)) hk transfer hits
  exact ⟨x,xt,xf,fun m hm => (hx m hm).2⟩

/-- In each patch there is a decreasing lower cutoff with a *common*
upper rectangle. The components grow as the cutoff decreases. -/
def Nested (D : ChartData γ) (t r M : ℝ) (x : Four) (S : ℝ → Set Four) : Prop :=
  side x = M ∧ AntitoneOn S (Ioo 0 M) ∧
  ∀ m ∈ Ioo (0:ℝ) M, x ∈ S m ∧ IsCompact (S m) ∧ IsConnected (S m) ∧
    S m ⊆ band D t r m M ∧ Forces (S m) (Demand D m M)

theorem nested (h : Site D t) (hr : 0 < r) (hr' : r < 1/4) :
    ∃ M > (0:ℝ), ∀ f : Four → I, Continuous f →
      ∃ x : Four, Shape D x (f x) ∧ ∃ S : ℝ → Set Four, Nested D t r M x S := by
  obtain ⟨M,hM,band'⟩ := h r hr
  refine ⟨M,hM,?_⟩
  intro f cf
  obtain ⟨x,hx,shape,all⟩ := anchor hr' hM band' cf
  refine ⟨x,shape,fun m => connectedComponentIn (band D t r m M) x,
    le_antisymm hx.2.2.2 hx.2.2.1,fun _ _ _ _ e => connectedComponentIn_mono x (smaller e),?_⟩
  intro m hm
  have ht : x ∈ band D t r m M := smaller hm.2.le hx
  exact ⟨mem_connectedComponentIn ht,compact_component (PatchCompact.compact D hr' hm.1) ht,
    isConnected_connectedComponentIn_iff.mpr ht,connectedComponentIn_subset _ _,all m hm⟩

theorem nested_rect (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (h : Site D t) (hr : 0 < r) (hr' : r < 1/4) :
    ∃ M > (0:ℝ), ∃ x : Four, PrincipalRays.OrderedRectangle D x ∧
      ∃ S : ℝ → Set Four, Nested D t r M x S := by
  obtain ⟨M,hM,all⟩ := nested h hr hr'
  obtain ⟨x,sh,S,hs⟩ := all (fun _ => PrincipalSweep.mid) continuous_const
  have a := hs.2.2 (M/2) ⟨half_pos hM,half_lt_self hM⟩
  exact ⟨M,hM,x,SweepExits.rectangle D hn (a.2.2.2.1 a.1).2.1 sh,S,hs⟩

/-- One connected set of genuine configurations works at all scales.
The union need not be compact. It contains compact connected witnesses
on *every* truncated band. -/
theorem union {S : ℝ → Set Four} {x : Four} (hM : 0 < M)
    (h : Nested D t r M x S) :
    ∃ U : Set Four, IsConnected U ∧ x ∈ U ∧
      (∀ q ∈ U, ClosedPatch γ t r q ∧ Allowed D q ∧ side q ∈ Ioc (0:ℝ) M) ∧
      (∀ m ∈ Ioo (0:ℝ) M, S m ⊆ U) := by
  let J := Ioo (0:ℝ) M
  let j : J := ⟨M/2,half_pos hM,half_lt_self hM⟩
  let u : J → Set Four := fun i => S i
  have part (i : J) := h.2.2 _ i.property
  have common : x ∈ ⋂ i, u i := mem_iInter.mpr fun i => (part i).1
  have present : x ∈ ⋃ i, u i := mem_iUnion.mpr ⟨j,(part j).1⟩
  have con : IsPreconnected (⋃ i, u i) := isPreconnected_iUnion ⟨x,common⟩
    (fun i => (part i).2.2.1.isPreconnected)
  refine ⟨_,⟨⟨x,present⟩,con⟩,present,?_,fun m hm => subset_iUnion u ⟨m,hm⟩⟩
  intro q hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hq
  obtain ⟨loc,ok,lo,hi'⟩ := (part i).2.2.2.1 hi
  exact ⟨loc,ok,i.2.1.trans_le lo,hi'⟩

end SquarePeg.NestedSweep
end
