import SquarePeg.EncounterFrame

/-!
# The diameter cutoff through all collapsed limits

The original middle interval can tend to a whole turn. A genuine
output pair then need not have a genuine input parent without a cutoff.
-/
noncomputable section
namespace SquarePeg.Encounter.Frame
open Set
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} (F : Frame Γ K)

def diam (x : K) := Metric.diam (Γ '' Icc (F.c x) (F.d x))

def cut (p : K × I) := 2*F.diam p.1 - dist (Γ (F.r p)) (Γ (F.d p.1))

theorem ccut : Continuous F.cut :=
  (continuous_const.mul
    ((ArcGauge.continuous_arc_diameter F.cg F.cc F.cd F.last).comp continuous_fst)).sub
      ((F.cg.comp F.cr).dist (F.cg.comp (F.cd.comp continuous_fst)))

theorem separated {p : K × I} (k : F.proj p ∈ strip) :
    0 < dist (Γ (F.r p)) (Γ (F.d p.1)) := by
  change F.d p.1 < F.r p + 1 ∧ F.r p + 1 < F.d p.1 + 1 at k
  exact dist_pos.mpr (F.distinct (by linarith) k.1)

theorem short_final {p : K × I} (h : p.1 ∉ F.live) (k : F.proj p ∈ strip) :
    F.c p.1 = F.d p.1 := by
  have y := F.inside p
  have e := F.separated k
  by_contra n
  have cd := (F.last p.1).lt_of_ne n
  have bd := (F.bc p.1).trans_lt cd
  have eq := (F.wrap p.1).eq_or_lt.resolve_right (fun l => h ⟨bd,l⟩)
  have same : Γ (F.c p.1) = Γ (F.d p.1) := by
    apply sub_eq_zero.mp
    rw [F.rot,eq,F.period,sub_self,mul_zero]
  have bc := (F.bc p.1).lt_of_ne (by
    intro z
    have r := le_antisymm (y.2.trans z.ge) y.1
    rw [r,z,same,dist_self] at e
    exact lt_irrefl _ e)
  exact F.distinct cd (by linarith) same

theorem drops {p : K × I} (h : p.1 ∉ F.live) (k : F.proj p ∈ strip) :
    F.cut p < 0 := by
  have z : F.diam p.1 = 0 := by
    simp [diam,F.short_final h k]
  unfold cut
  linarith [F.separated k]

theorem keep {p : ↥F.live × I} {s : ℝ}
    (m : s ∈ Icc (F.c p.1) (F.d p.1))
    (e : dist (Γ (F.r (inc F.live p))) (Γ (F.d p.1)) = dist (Γ s) (Γ (F.d p.1))) :
    0 < F.cut (inc F.live p) := by
  have pos := F.separated (F.in_strip p)
  have bound : dist (Γ s) (Γ (F.d p.1)) ≤ F.diam p.1 :=
    Metric.dist_le_diam_of_mem (isCompact_Icc.image F.cg).isBounded
      ⟨s,m,rfl⟩ ⟨_,right_mem_Icc.mpr (F.last p.1),rfl⟩
  change 0 < 2*F.diam p.1 - dist (Γ (F.r (inc F.live p))) (Γ (F.d p.1))
  change 0 < dist (Γ (F.r (inc F.live p))) (Γ (F.d p.1)) at pos
  linarith

theorem keep_last (x : F.live) : 0 < F.cut (inc F.live (x,1)) :=
  F.keep (left_mem_Icc.mpr (F.last x)) (by simp [inc,F.finish])

/-- The two prescribed limiting parents and a barrier between their projections. -/
structure Ends (H : Set (ℝ × ℝ)) : Prop where
  inner : H ⊆ strip
  tips : ∃ x y : K, x ∈ closure F.live ∧ y ∈ closure F.live ∧
    F.b x = F.c x ∧ F.b y = F.c y ∧
    Barrier stripᶜ H (F.d x,F.b x+1) (F.d y,F.b y+1)

theorem passage {H} (d : F.Ends H) : Passage F.live F.proj H F.cut := by
  refine ⟨F.cproj,F.ccut,fun _ h k => F.drops h (d.inner k),?_⟩
  obtain ⟨x,y,hx,hy,ix,iy,b⟩ := d.tips
  refine ⟨_,_,_,_,_,b,hx,hy,?_,?_,fun p k => k (F.in_strip p)⟩
  · intro t; simp [proj,r,ix]
  · intro t; simp [proj,r,iy]

end SquarePeg.Encounter.Frame
