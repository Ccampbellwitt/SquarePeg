import SquarePeg.ClipMirror

/-!
# A supported level must encounter a failure of the two local extrema

One marker extension is used for the entire full window. The cut
need be horizontal only locally at selected contacts on its zero set.
-/
noncomputable section
namespace SquarePeg.Run
open Set SidePasting Filter Topology Real

variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g Q : Plane → ℝ}
    {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}

/-- A calibrated prediction with a cyclically earlier parameter at
every charged contact. The parameter is read on the zero set only. -/
structure Scan (γ : ℝ → ℂ) (ρ : ℂ → ℝ) (F : Plane → ℂ) (g : Plane → ℝ)
    (k : Plane → ℤ) : Prop where
  curve : Continuous γ
  per : Function.Periodic γ 1
  apart : ∀ z ∈ band 1, γ z.1 ≠ γ z.2
  small : ∀ ε : ℝ, 0 < ε → ∃ b > 0, ∀ z ∈ band b, lengthAt γ z < ε
  signed : Continuous ρ
  pred : Continuous F
  scale : ∀ z, dist (F z) (γ z.2) = (√2)⁻¹ * lengthAt γ z
  chart : ∀ x, ∃ S, IsCompact S ∧ InjOn γ S ∧ x ∈ S ∧
    ∀ᶠ y in 𝓝 (γ x), ρ y = 0 → y ∈ γ '' S
  label : ContinuousOn k {z ∈ band 1 | (ρ ∘ F) z = 0}
  mark : ContinuousOn g {z ∈ band 1 | (ρ ∘ F) z = 0}
  hit : ∀ z ∈ band 1, (ρ ∘ F) z = 0 → k z ≠ 0 →
    g z < z.1 ∧ z.2 < g z + 1 ∧ F z = γ (g z)

namespace Scan
variable (h : Scan γ ρ F g k)
include h

theorem detect (st : T ⊆ band 1)
    (sup : Sustains (ρ ∘ F) j k p q T (band 1) K)
    (link : Links (ρ ∘ F) (band 1) p q)
    (active : ∀ z ∈ K, k z ≠ 0)
    {A : Set Plane} (at' : A ⊆ T) (ac : IsCompact A) (ca : IsPreconnected A)
    (ap : p ∈ A) (aq : q ∈ A)
    {Φ : ℝ → ℝ → ℝ} (c : ∀ u : Plane → ℝ, Continuous u →
      Continuous (fun z => Φ (u z) z.2))
    (row : ∀ z ∈ K, Φ (g z) z.2 = 0 →
      ∀ u : Plane → ℝ, Continuous u → u z = g z → OnRow (fun z => Φ (u z) z.2) z)
    (clip : ∀ z ∈ A, (ρ ∘ F) z = 0 →
      j z = (if Φ (g z) z.2 ≤ 0 then k z else 0) ∧ (Φ (g z) z.2 = 0 → k z = 0)) :
    ∃ z ∈ K, Φ (g z) z.2 = 0 ∧ ¬ Stationary γ g z := by
  obtain ⟨w,wt,aw,full⟩ := sup _ at' ac
  obtain ⟨B,bt,bc,cb,bp,bq,free⟩ := link
  obtain ⟨L,s,_,cover⟩ := windows (band_open 1) (band_convex 1) (bt bp) (bt bq)
    (h.signed.comp h.pred) h.label
  obtain ⟨n,t⟩ := cover _ (union_subset (wt.trans st) bt) (w.compact.union bc)
  let d := L n
  have wd : w.D ⊆ d.D := subset_union_left.trans (t.trans interior_subset)
  have bd : B ⊆ d.D := subset_union_right.trans (t.trans interior_subset)
  obtain ⟨l,pl,low,C,ct,cc,dc,slide⟩ := buffer h.curve h.apart (s n) d.compact ⟨p,d.left⟩
  obtain ⟨v,vt,cv,wv,ξ,hξ,sub⟩ := full _ ct cc
  have dv : d.D ⊆ v.D := dc.trans (cv.trans interior_subset)
  let Z := {z ∈ v.D | (ρ ∘ F) z = 0}
  have closed : IsClosed Z :=
    v.compact.isClosed.inter (isClosed_eq v.cont continuous_const)
  have cz : ContinuousOn g Z := h.mark.mono (fun _ m => ⟨vt m.1,m.2⟩)
  obtain ⟨u,cu,matchZ⟩ := extend_mark closed _ (continuousOn_iff_continuous_restrict.mp cz)
  have eq (z : Plane) (m : z ∈ Z) : u z = g z := matchZ ⟨z,m⟩
  let Q : Plane → ℝ := fun z => Φ (u z) z.2
  have hz : v.part ξ ⊆ Z := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z.val.property,z.property⟩
  have ne (z) (m : z ∈ v.part ξ) : F z = γ (u z) ∧ F z ≠ γ z.2 := by
    rw [eq z (hz m)]
    exact ⟨(h.hit _ (vt (hz m).1) (hz m).2 (active z (sub m))).2.2,
      dist_pos.mp (by
        rw [h.scale]
        exact mul_pos Diagonal.scale.1 (dist_pos.mpr (h.apart _ (vt (hz m).1))))⟩
  have aeq (z) (m : z ∈ A) (r : (ρ ∘ F) z = 0) : Q z = Φ (g z) z.2 :=
    congrArg (fun x => Φ x z.2) (eq z ⟨wv (interior_subset (aw m)),r⟩)
  have off : ∀ z ∈ A ∪ B, Q z = 0 → z ∉ v.part ξ := by
    intro z m qz i
    rcases m with a|b
    · exact active z (sub i) ((clip z a (hz i).2).2 ((aeq z a (hz i).2).symm.trans qz))
    exact (free z b).ne (hz i).2
  by_contra! bad
  apply w.compare_clip d v wd dv hξ ac (aw.trans interior_subset) ca ap aq bc bd cb bp bq
    free (c u cu).continuousOn
    (fun z a r => by rw [show Φ (u z) z.2 = _ from aeq z a r]; exact (clip z a r).1)
    (fun z a r e => (clip z a r).2 ((aeq z a r).symm.trans e)) off
  refine equal_above v ξ h.curve h.signed h.pred cu h.scale h.chart ne (c u cu) off
    pl (s n) low (fun z m x e d => cv (slide z m x e d)) ?_ ?_
  · intro z m e
    have a := eq z (hz m)
    exact row z (sub m) (by rwa [← a]) u cu a
  intro z m e
  have a := eq z (hz m)
  unfold Stationary
  rw [a]
  exact bad z (sub m) (by rwa [← a])

end Scan
end SquarePeg.Run
