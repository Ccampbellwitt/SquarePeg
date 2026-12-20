import SquarePeg.ClipBack

/-!
# Two choices of center on the same oriented sweep

For every pair, x < a < b < x+1, with x the lift of the
genuine G contact. The two existential statements use the same
family. They need not return the same pair.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal.Full
open Set Run Test Real

variable {γ : ℝ → ℂ} {a : Sectors γ} {b x y L : ℝ} {K : Set Plane}
    (w : Full a b x y L K) (h : Calibrated a)
include w

theorem genuine {z : Plane} (m : z ∈ K) :
    origin a z < z.1 ∧ z.1 < z.2 ∧ z.2 < origin a z + 1 ∧
      pred γ z = γ (origin a z) := by
  obtain ⟨_,_,t,_⟩ := w.common
  obtain ⟨l,r,u,f,_⟩ := t.data m
  exact ⟨l,r,u,f⟩

include h

theorem ratios {s : ℝ} (ps : 0 < s) (lt : s < √2) :
    (∃ z ∈ K, firstRadius γ (origin a z) z.2 = s * otherRadius γ (origin a z) z.2 ∧
      StrictAt γ (origin a z) z.1 z.2) ∧
    ∃ z ∈ K, otherRadius γ (origin a z) z.1 = s * firstRadius γ (origin a z) z.1 ∧
      StrictBack γ (origin a z) z.1 z.2 := by
  obtain ⟨_,_,f,r⟩ := w.common
  obtain ⟨z,m,e,t⟩ := r.ratios ps lt
  have b := back_strict h t
  rw [back_first,back_other,back_mark] at e
  rw [back_mark] at b
  exact ⟨f.ratios ps lt,rev z,m,e,b⟩

theorem prescribed {f : ℝ → ℝ} (cf : Continuous f) {d : ℝ} (hd : 0 < d)
    (lo : ∀ y, d ≤ f y) (hi : ∀ y, f y ≤ eccentricity γ y) :
    (∃ z ∈ K, firstRadius γ (origin a z) z.2 = f z.2 ∧
      otherRadius γ (origin a z) z.2 = eccentricity γ z.2 ∧
      StrictAt γ (origin a z) z.1 z.2) ∧
    ∃ z ∈ K, otherRadius γ (origin a z) z.1 = f z.1 ∧
      firstRadius γ (origin a z) z.1 = eccentricity γ z.1 ∧
      StrictBack γ (origin a z) z.1 z.2 := by
  obtain ⟨_,_,g,r⟩ := w.common
  obtain ⟨z,m,e,u,t⟩ := r.prescribed (cf.comp continuous_id.neg) hd
    (fun y => lo (-y)) (fun y => (hi (-y)).trans_eq (back_ecc h y).symm)
  have b := back_strict h t
  rw [back_first,back_mark] at e
  rw [back_other,back_mark,back_ecc h] at u
  rw [back_mark] at b
  exact ⟨g.prescribed cf hd lo hi,rev z,m,e,u,b⟩

theorem ties {l : ℝ} (pr : Protects γ l) :
    (∃ z ∈ K, StrictAt γ (origin a z) z.1 z.2 ∧ l ≤ dist (pred γ z) (γ z.2) ∧
      ∃ u v, Split γ (origin a z) z.2 u v ∧ l ≤ dist (γ u) (γ v)) ∧
    ∃ z ∈ K, StrictBack γ (origin a z) z.1 z.2 ∧ l ≤ dist (pred γ z) (γ z.1) ∧
      ∃ u v, Split γ (origin a z) z.1 u v ∧ l ≤ dist (γ u) (γ v) := by
  obtain ⟨_,_,g,r⟩ := w.common
  constructor
  · obtain ⟨z,m,t,s,f⟩ := g.protected_split pr
    exact ⟨z,m,t,by rw [(w.genuine m).2.2.2]; exact s,f⟩
  obtain ⟨z,m,t,d,u,v,s⟩ := r.split
  have f := back_split h s
  have b := back_strict h t
  rw [back_mark] at f b
  have e : dist (γ (origin a (rev z))) (γ (rev z).1) ≤ (√2)⁻¹ * eccentricity γ (rev z).1 := by
    rw [← back_mark,h.periodic.sub_eq,rev_fst,← back_ecc h z.2]
    exact d
  obtain ⟨j,k⟩ := pr _ _ _ _ f e
  refine ⟨rev z,m,b,?_,_,_,f,k⟩
  rw [(w.genuine (show rev z ∈ K from m)).2.2.2]
  exact j

end SquarePeg.SidePasting.Diagonal.Full
