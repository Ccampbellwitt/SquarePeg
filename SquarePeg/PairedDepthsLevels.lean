import SquarePeg.PairedDepthsSpan
import Mathlib.Topology.UrysohnsLemma

/-!
# Exact levels of the action, including zero

A component of the selected tangencies joins the top to a prescribed
continuous action test, staying on or above the test. It is enough for
the test to be bounded below by a nonnegative constant attained across
the top. The end faces and one rail must lie above that constant.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Set

variable {U m f e : Vec → ℝ} {D : Vec → Vec} {b c : ℝ}

def crossings (b : ℝ) : Set Vec :=
  domain ∩ {x | (x 2 = 0 ∨ x 2 = 1) ∨ x 0 = 1 ∧ x 1 = b}

theorem crossings_compact (b : ℝ) : IsCompact (crossings b) := by
  apply domain_compact.inter_right
  simp only [setOf_or,setOf_and]
  exact ((isClosed_eq (continuous_apply _) continuous_const).union
    (isClosed_eq (continuous_apply _) continuous_const)).union
    ((isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const))

theorem Passage.lower (h : Passage U b c) (x : Vec) (hx : x ∈ crossings b) : c < U x := by
  rcases hx with ⟨a,e|⟨l,r⟩⟩
  · exact h.ends _ a e
  exact h.rail _ a l r

theorem Passage.above (h : Passage U b c) (cu : Continuous U) :
    ∃ d > c, Passage U b d := by
  by_cases ne : (crossings b).Nonempty
  · obtain ⟨x,hx,least⟩ := (crossings_compact b).exists_isMinOn ne cu.continuousOn
    obtain ⟨d,lo,hi⟩ := exists_between (h.lower _ hx)
    exact ⟨d,lo,h.low,h.high,fun _ hy he =>
      hi.trans_le (least (show _ ∈ crossings b from ⟨hy,Or.inl he⟩)),fun _ hy l r =>
      hi.trans_le (least (show _ ∈ crossings b from ⟨hy,Or.inr ⟨l,r⟩⟩))⟩
  exact ⟨c+1,by linarith,h.low,h.high,
    fun _ hy he => (ne ⟨_,hy,Or.inl he⟩).elim,
    fun _ hy l r => (ne ⟨_,hy,Or.inr ⟨l,r⟩⟩).elim⟩

def levelSet (U : Vec → ℝ) (D : Vec → Vec) (m e : Vec → ℝ) :=
  domain ∩ {x | Tangent D x ∧ 0 ≤ m x ∧ e x ≤ U x}

theorem level_compact (reg : RegularBox U D) (sel : Selected D m) (ce : Continuous e) :
    IsCompact (levelSet U D m e) := by
  apply domain_compact.inter_right
  simp only [Tangent,setOf_and]
  exact ((isClosed_eq ((continuous_apply _).comp reg.slopes) continuous_const).inter
    (isClosed_eq ((continuous_apply _).comp reg.slopes) continuous_const)).inter
    ((isClosed_le continuous_const sel.cont).inter (isClosed_le ce reg.cont))


theorem no_separation (reg : RegularBox U D) (sel : Selected D m)
    (h : Passage U b c) (p : 0 ≤ c) (sep : SeparatesLevel U D m f c) : False := by
  let K := levelSet U D m (fun _ => c) ∩ {x | 0 ≤ f x}
  have ck : IsCompact K := (level_compact reg sel continuous_const).inter_right
    (isClosed_le continuous_const sep.cont)
  have hi (x : Vec) (hx : x ∈ K) : 0 < f x ∧ c < U x :=
    sep.clear x hx.1.1 hx.1.2.1 hx.1.2.2.1 hx.2 hx.1.2.2.2
  obtain ⟨a,pa,g⟩ : ∃ a > c, ∀ x ∈ K, a < U x := by
    by_cases ne : K.Nonempty
    · obtain ⟨x,hx,l⟩ := ck.exists_isMinOn ne reg.cont.continuousOn
      obtain ⟨a,pa,xa⟩ := exists_between (hi x hx).2
      exact ⟨a,pa,fun _ hy => xa.trans_le (l hy)⟩
    exact ⟨c+1,by linarith,fun _ hx => (ne ⟨_,hx⟩).elim⟩
  obtain ⟨d,ld,hd⟩ := h.above reg.cont
  have path : Passage U b (min a d) :=
    ⟨h.low,h.high,fun x hx e => (min_le_right _ _).trans_lt (hd.ends _ hx e),
      fun x hx l r => (min_le_right _ _).trans_lt (hd.rail _ hx l r)⟩
  have gt := lt_min pa ld
  apply no_separation_pos reg sel path (p.trans_lt gt) (f := f)
  refine ⟨sep.cont,sep.top,?_⟩
  intro x hx tg mm ff up
  have k : x ∈ K := ⟨⟨hx,tg,mm,gt.le.trans up⟩,ff⟩
  exact ⟨(hi x k).1,(min_le_left _ _).trans_lt (g x k)⟩

/-- The compact set above a test contains a single connected component
meeting both equality and the top face. The test can inspect the full
placement, including the retreat. -/
theorem component_at_test (reg : RegularBox U D) (sel : Selected D m)
    (h : Passage U b c) (p : 0 ≤ c) (ce : Continuous e)
    (above : ∀ x ∈ domain, c ≤ e x) (same : ∀ x ∈ domain, x 0 = 1 → e x = c) :
    ∃ C ⊆ levelSet U D m e, IsCompact C ∧ IsConnected C ∧
      (∃ x ∈ C, U x = e x) ∧ ∃ y ∈ C, y 0 = 1 := by
  let S := levelSet U D m e
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (level_compact reg sel ce)
  let low : Set S := {x | U x.val = e x.val}
  let top : Set S := {x | x.val 0 = 1}
  have cl : IsClosed low := isClosed_eq (reg.cont.comp continuous_subtype_val)
    (ce.comp continuous_subtype_val)
  have ct : IsClosed top :=
    isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const
  by_contra neg
  obtain ⟨V,hV,vl,vt⟩ := (OuterArc.clopen_separation_iff cl ct).mpr (by
    intro x hx
    apply disjoint_left.mpr
    intro y hy yt
    exact neg ⟨Subtype.val '' connectedComponent x,fun _ ⟨z,_,ez⟩ => ez ▸ z.property,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨x.val,⟨x,mem_connectedComponent,rfl⟩,hx⟩,⟨y.val,⟨y,hy,rfl⟩,yt⟩⟩)

  let N := (levelSet U D m (fun _ => c) ∩ {x | U x ≤ e x}) ∪ Subtype.val '' V
  let H := {x : Vec | x 0 = 1} ∪ Subtype.val '' Vᶜ
  have cn : IsClosed N :=
    ((level_compact reg sel continuous_const).isClosed.inter (isClosed_le reg.cont ce)).union
      (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have ch : IsClosed H := (isClosed_eq (continuous_apply _) continuous_const).union
    (hV.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have dis : Disjoint N H := by
    apply disjoint_left.mpr
    rintro z (a|⟨x,hx,rfl⟩) (b'|⟨y,hy,hey⟩)
    · have eq := le_antisymm (show U z ≤ e z from a.2) ((same _ a.1.1 b').le.trans a.1.2.2.2)
      have hz : z ∈ S := ⟨a.1.1,a.1.2.1,a.1.2.2.1,eq.ge⟩
      exact disjoint_left.mp vt (vl (show (⟨z,hz⟩ : S) ∈ low from eq)) b'
    · subst z
      exact hy (vl (le_antisymm a.2 y.property.2.2.2))
    · exact disjoint_left.mp vt hx b'
    · exact hy ((Subtype.ext hey.symm : x=y) ▸ hx)
  obtain ⟨u,un,uh,_⟩ := exists_continuous_zero_one_of_isClosed cn ch dis
  apply no_separation reg sel h p (f := fun x => 2*u x - 1)
  refine ⟨by fun_prop,?_,?_⟩
  · intro x _ hx
    norm_num [uh (show x ∈ H from Or.inl hx)]
  intro z hz tg mm ff up
  have nz : z ∉ N := by
    intro mem
    norm_num [un mem] at ff
  have g : e z < U z :=
    lt_of_not_ge fun bad => nz (Or.inl ⟨⟨hz,tg,mm,up⟩,bad⟩)
  have zs : z ∈ S := ⟨hz,tg,mm,g.le⟩
  have high : z ∈ H :=
    Or.inr ⟨⟨z,zs⟩,fun v => nz (Or.inr ⟨⟨z,zs⟩,v,rfl⟩),rfl⟩
  exact ⟨by norm_num [uh high],(above _ hz).trans_lt g⟩


theorem RegularBox.action_window (reg : RegularBox U D) (sel : Selected D m)
    (rail : Rail U b) (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ d > (0:ℝ), ∀ c ∈ Icc 0 d, ∀ e : Vec → ℝ, Continuous e →
      (∀ x ∈ domain, c ≤ e x) → (∀ x ∈ domain, x 0 = 1 → e x = c) →
      ∃ C ⊆ levelSet U D m e, IsCompact C ∧ IsConnected C ∧
        (∃ x ∈ C, U x = e x) ∧ ∃ y ∈ C, y 0 = 1 := by
  have h : Passage U b 0 := by
    refine ⟨hb.1,hb.2,?_,rail⟩
    intro x hx k
    rcases k with k|k
    · exact (reg.left x hx k).1
    exact (reg.right x hx k).1
  obtain ⟨d,dp,path⟩ := h.above reg.cont
  refine ⟨d,dp,?_⟩
  intro v hv u cu a l
  have pass : Passage U b v :=
    ⟨hb.1,hb.2,fun x hx g => hv.2.trans_lt (path.ends x hx g),
      fun x hx i j => hv.2.trans_lt (path.rail x hx i j)⟩
  exact component_at_test reg sel pass hv.1 cu a l

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
