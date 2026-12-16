import SquarePeg.HullExclusion

/-!
# A common interval between two outer marks

On a connected family the first and last marks cannot both be
strictly behind their opposite arcs unless the parameter intervals
share a fixed interval of positive length. A common limit is already
impossible, even for different sequences. The lifts need no bounds.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
  {γ : ℝ → ℂ} {c b : T → ℝ}

/-- Only the two endpoint maps have to be continuous. -/
structure Outer (γ : ℝ → ℂ) (c b : T → ℝ) : Prop where
  cg : Continuous γ
  per : Function.Periodic γ 1
  inj : ∀ m M, M-m < 1 → InjOn γ (Icc m M)
  cc : Continuous c
  cb : Continuous b
  ord : ∀ t, c t < b t
  left : ∀ t, Behind γ (Icc (c t) (b t)) (γ (c t))
  right : ∀ t, Behind γ (Icc (c t) (b t)) (γ (b t))

namespace Outer
variable (s : Outer γ c b)
include s

private theorem first (z : ℝ) {t u : T} (lt : c t < z) (gt : z < c u) :
    ∃ w, c w = z := by
  obtain ⟨w,_,e⟩ := isPreconnected_univ.intermediate_value
    (mem_univ t) (mem_univ u) s.cc.continuousOn ⟨lt.le,gt.le⟩
  exact ⟨w,e⟩

private theorem last (z : ℝ) {t u : T} (lt : b t < z) (gt : z < b u) :
    ∃ w, b w = z := by
  obtain ⟨w,_,e⟩ := isPreconnected_univ.intermediate_value
    (mem_univ t) (mem_univ u) s.cb.continuousOn ⟨lt.le,gt.le⟩
  exact ⟨w,e⟩

theorem lower_bound (t u : T) : c t-1 < c u := by
  by_contra! hyp
  apply open_period s.cg s.per (c t-1)
  intro z hz
  obtain ⟨w,rfl⟩ := s.first z (hyp.trans_lt hz.1) (show z < c t by linarith [hz.2])
  exact (s.left w).mono (subset_univ _)

theorem upper_bound (t u : T) : b u < b t+1 := by
  by_contra! hyp
  apply open_period s.cg s.per (b t)
  intro z hz
  obtain ⟨w,rfl⟩ := s.last z hz.1 (hz.2.trans_le hyp)
  exact (s.right w).mono (subset_univ _)

theorem gap [Nonempty T] : iSup c < iInf b := by
  let u := Classical.arbitrary T
  have lo : BddBelow (range c) := by
    refine ⟨c u-1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (s.lower_bound u t).le
  have hi : BddAbove (range b) := by
    refine ⟨b u+1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (s.upper_bound u t).le
  have lc (t : T) : iInf c ≤ c t := ciInf_le lo _
  have ub (t : T) : b t ≤ iSup b := le_ciSup hi _
  have hc : BddAbove (range c) := by
    refine ⟨iSup b,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (s.ord t).le.trans (ub t)
  have lb : BddBelow (range b) := by
    refine ⟨iInf c,?_⟩
    rintro _ ⟨t,rfl⟩
    exact (lc t).trans (s.ord t).le
  by_contra! bad
  have cut : iInf b ∈ Icc (iInf c) (iSup b) :=
    ⟨le_ciInf (fun t => (lc t).trans (s.ord t).le), (ciInf_le lb u).trans (ub u)⟩
  apply incompatible s.cg (fun t => by simpa using (s.per (t-1)).symm)
    (s.inj _ _) ((lc u).trans_lt ((s.ord u).trans_le (ub u))) cut
  · intro z hz _
    obtain ⟨_,⟨t,rfl⟩,_,lt⟩ := (isGLB_ciInf lo).exists_between hz.1
    obtain ⟨_,⟨v,rfl⟩,gt,_⟩ := (isLUB_ciSup hc).exists_between (hz.2.trans_le bad)
    obtain ⟨w,rfl⟩ := s.first z lt gt
    exact (s.left w).mono (Icc_subset_Icc le_rfl (ub w))
  intro z hz
  obtain ⟨_,⟨t,rfl⟩,_,lt⟩ := (isGLB_ciInf lb).exists_between hz.1
  obtain ⟨_,⟨v,rfl⟩,gt,_⟩ := (isLUB_ciSup hi).exists_between hz.2
  obtain ⟨w,rfl⟩ := s.last z lt gt
  exact (s.right w).mono (Icc_subset_Icc (lc w) le_rfl)

theorem common_interval [Nonempty T] : ∃ r R, r < R ∧ ∀ t, c t < r ∧ R < b t := by
  obtain ⟨r,lr,hr⟩ := exists_between s.gap
  obtain ⟨R,lR,hR⟩ := exists_between hr
  let u := Classical.arbitrary T
  have hc : BddAbove (range c) := by
    refine ⟨c u+1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact show c t ≤ c u+1 by linarith [s.lower_bound t u]
  have lb : BddBelow (range b) := by
    refine ⟨b u-1,?_⟩
    rintro _ ⟨t,rfl⟩
    exact show b u-1 ≤ b t by linarith [s.upper_bound t u]
  exact ⟨r,R,lR,fun t => ⟨(le_ciSup hc t).trans_lt lr,hR.trans_le (ciInf_le lb t)⟩⟩

theorem no_common {f g : ℕ → T} {a : ℝ}
    (h : Tendsto (c ∘ f) atTop (𝓝 a)) (k : Tendsto (b ∘ g) atTop (𝓝 a)) : False := by
  haveI : Nonempty T := ⟨f 0⟩
  obtain ⟨r,R,lt,bd⟩ := s.common_interval
  exact not_le_of_gt lt ((ge_of_tendsto k
    (Eventually.of_forall (fun j => (bd (g j)).2.le))).trans
    (le_of_tendsto h (Eventually.of_forall (fun j => (bd (f j)).1.le))))

end Outer
end SquarePeg.Hull
