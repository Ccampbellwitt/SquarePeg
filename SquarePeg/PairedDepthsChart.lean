import SquarePeg.PairedDepthsChartRail
import SquarePeg.PairedDepthsChartFailure
import SquarePeg.PairedDepthsChartWeight

/-! # Positive tangencies for arbitrary continuous shares of the signed shift

All selected tangencies lie strictly within the central interval where
the taper does not affect either the share or its primitive.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Set Lattice

variable {f g F G θ : ℝ → ℝ} {T : ℝ} {x : Vec}

theorem prescribed_data (hf : InCone f) (hg : InCone g)
    (v : (prescribed T θ).Valid T) (hx : x ∈ domain)
    (tz : Tangent ((prescribed T θ).gradient f g T) x)
    (pos : 0 < (prescribed T θ).gradient f g T x 0) :
    let s := (prescribed T θ).left T x
    let t := (prescribed T θ).right T x
    let h := terrainH T x
    |t-s| < T ∧ t = T*x 0 + (∫ z in (0:ℝ)..(t-s), θ z) ∧
      h < f s+g t ∧ tangentGap f g s t h (θ (t-s)) = 0 := by
  have lt := shift_lt hf hg v hx tz pos
  dsimp only
  rw [diff]
  refine ⟨lt,?_,outer v.pos tz pos,?_⟩
  · unfold right
    rw [prescribed_u v.pos θ lt.le]
  rw [← tapered_eq v.pos θ lt.le]
  exact (inner v.pos tz).2

theorem prescribed_failed (hf : InCone f) (hg : InCone g)
    (v : (prescribed T θ).Valid T)
    (h : Failed ((prescribed T θ).action F G T) ((prescribed T θ).gradient f g T)) :
    ∃ s t h u, NonnegativeInner f g (s,t,h) ∧ |t-s| < T ∧
      t = T + (∫ z in (0:ℝ)..(t-s), θ z) ∧ 0 < u ∧ u ≤ h ∧ h < f s+g t ∧
      tangentGap f g s t h (θ (t-s)) = 0 ∧
      jointMass F G s t u ≤ (u^2-(t-s)^2)/2 := by
  obtain ⟨s,t,h,u,k,lt,eq,up,uh,o,d,m⟩ := failed hf hg v h
  rw [prescribed_u v.pos θ lt.le] at eq
  refine ⟨s,t,h,u,k,lt,eq,up,uh,o,?_,m⟩
  rw [← tapered_eq v.pos θ lt.le]
  exact d

theorem zero_top (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (hx : x ∈ domain) (a : x 0 = 1)
    (tz : Tangent ((prescribed T (fun _ => 0)).gradient f g T) x)
    (pos : 0 < (prescribed T (fun _ => 0)).gradient f g T x 0) :
    (prescribed T (fun _ => 0)).right T x = T := by
  have v := prescribed_valid (θ := fun _ => 0) tp continuous_const (fun _ => ⟨le_rfl,zero_le_one⟩)
  have lt := shift_lt hf hg v hx tz pos
  rw [right,prescribed_zero tp lt.le,a,mul_one,add_zero]

theorem zero_failed (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (h : Failed ((prescribed T (fun _ => 0)).action F G T)
      ((prescribed T (fun _ => 0)).gradient f g T)) :
    ∃ s h u, NonnegativeInner f g (s,T,h) ∧ |T-s| < T ∧
      0 < u ∧ u ≤ h ∧ h < f s+g T ∧ leftChange f s T h = 0 ∧
      jointMass F G s T u ≤ (u^2-(T-s)^2)/2 := by
  have v := prescribed_valid (θ := fun _ => 0) tp continuous_const (fun _ => ⟨le_rfl,zero_le_one⟩)
  obtain ⟨s,t,h,u,k,lt,eq,up,uh,o,d,m⟩ := prescribed_failed hf hg v h
  rw [intervalIntegral.integral_zero,add_zero] at eq
  subst t
  exact ⟨s,h,u,k,lt,up,uh,o,by simpa [tangentGap] using d,m⟩

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
