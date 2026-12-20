import SquarePeg.ClipScan

/-!
# Comparisons near each end of the genuine strip

The comparisons shrink only where they can meet zeros. They need
not converge to one common diagonal parameter.
-/
noncomputable section
namespace SquarePeg.Run
open Set SidePasting Filter Topology

variable {r g : Plane → ℝ} {j k : Plane → ℤ} {p q : Plane} {T K : Set Plane}
    {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ}

def Edges (r : Plane → ℝ) (j k : Plane → ℤ) (g : Plane → ℝ) (p q : Plane)
    (T : Set Plane) :=
  ∀ δ : ℝ, 0 < δ → ∃ A ⊆ T, IsCompact A ∧ IsPreconnected A ∧ p ∈ A ∧ q ∈ A ∧
    ∀ z ∈ A, r z = 0 → (j z = 0 ∧ k z = 0) ∨
      (j z = k z ∧ k z ≠ 0 ∧ z.2 - g z < δ) ∨
      (j z = 0 ∧ k z ≠ 0 ∧ g z + 1 - z.2 < δ)

/-- The support, the exterior connection and all short comparisons
are fixed before specifying the level. -/
structure Carrier (γ : ℝ → ℂ) (ρ : ℂ → ℝ) (F : Plane → ℂ)
    (g : Plane → ℝ) (j k : Plane → ℤ) (p q : Plane) (T K : Set Plane) : Prop where
  scan : Scan γ ρ F g k
  subset : T ⊆ band 1
  sup : Sustains (ρ ∘ F) j k p q T (band 1) K
  link : Links (ρ ∘ F) (band 1) p q
  active : ∀ z ∈ K, z ∈ band 1 ∧ (ρ ∘ F) z = 0 ∧ k z ≠ 0
  edges : Edges (ρ ∘ F) j k g p q T

theorem Edges.of_narrow {b x y : ℝ}
    (hr : Continuous r) (l : Outside r (band b) p x) (m : Outside r (band b) q y)
    (narrow : ∀ δ : ℝ, 0 < δ → ∃ t > 0, ∀ z ∈ band t, r z = 0 →
      (j z = 0 ∧ k z = 0) ∨
      (j z = k z ∧ k z ≠ 0 ∧ z.2 - g z < δ) ∨
      (j z = 0 ∧ k z ≠ 0 ∧ g z + 1 - z.2 < δ)) :
    Edges r j k g p q (band b) := by
  intro δ d
  obtain ⟨t,ht,e⟩ := narrow δ d
  have near {u : Plane} {a : ℝ} (h : Outside r (band b) u a) :
      ∃ w ∈ band t, Links r (band b) u w := by
    obtain ⟨S,s,c,m,f,n⟩ := h
    have h' : ∀ᶠ z : Plane in 𝓝 (a,a), z.2-z.1 < t :=
      (continuous_snd.sub continuous_fst).continuousAt.eventually (gt_mem_nhds (by simpa using ht))
    obtain ⟨w,v,w'⟩ := mem_closure_iff_nhds.mp f _ h'
    exact ⟨w,⟨(s w').1,v⟩,links (band_open _) hr m w' s c n⟩
  obtain ⟨u,ut,A,sa,ca,pa,p₀,u₀,na⟩ := near l
  obtain ⟨v,vt,B,sb,cb,pb,q₀,v₀,nb⟩ := near m
  have ab := (band_convex b).segment_subset (sa u₀) (sb v₀)
  have pc := (convex_segment (𝕜 := ℝ) u v).isPreconnected
  refine ⟨_,union_subset (union_subset sa ab) sb,
    (ca.union (Diagonal.segment_compact u v)).union cb,
    (pa.union u u₀ (left_mem_segment ℝ u v) pc).union v (.inr (right_mem_segment ℝ u v)) v₀ pb,
    .inl (.inl p₀),.inr q₀,?_⟩
  intro z hz r
  exact e z ((band_convex t).segment_subset ut vt
    ((hz.resolve_right (fun x => (nb _ x).ne r)).resolve_left (fun x => (na _ x).ne r))) r

namespace Carrier
variable (h : Carrier γ ρ F g j k p q T K)
include h

theorem nonstationary {Φ : ℝ → ℝ → ℝ}
    (c : ∀ u : Plane → ℝ, Continuous u → Continuous (fun z => Φ (u z) z.2))
    (row : ∀ z ∈ K, Φ (g z) z.2 = 0 →
      ∀ u : Plane → ℝ, Continuous u → u z = g z → OnRow (fun z => Φ (u z) z.2) z)
    {δ : ℝ} (d : 0 < δ)
    (lo : ∀ x y : ℝ, x < y → y-x < δ → Φ x y < 0)
    (hi : ∀ x y : ℝ, y < x+1 → x+1-y < δ → 0 < Φ x y) :
    ∃ z ∈ K, Φ (g z) z.2 = 0 ∧ ¬ Stationary γ g z := by
  obtain ⟨A,s,a,t,b,f,e⟩ := h.edges δ d
  apply h.scan.detect h.subset h.sup h.link (fun _ m => (h.active _ m).2.2)
    s a t b f c row
  intro z m u
  rcases e z m u with ⟨l,r⟩|⟨l,r,i⟩|⟨l,r,i⟩
  · exact ⟨by rw [l,r,ite_self],fun _ => r⟩
  · have v := h.subset (s m)
    have w := lo _ _ ((h.scan.hit _ v u r).1.trans (sub_pos.mp v.1)) i
    exact ⟨l.trans (if_pos w.le).symm,fun a => (w.ne a).elim⟩
  have w := hi _ _ (h.scan.hit _ (h.subset (s m)) u r).2.1 i
  exact ⟨l.trans (if_neg (not_le.mpr w)).symm,fun a => (w.ne' a).elim⟩

end Carrier
end SquarePeg.Run
