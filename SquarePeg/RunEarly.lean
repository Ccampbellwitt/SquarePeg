import SquarePeg.RunMarker
import SquarePeg.RunIndex

/-!
# The earlier G prediction in a calibrated short strip

Use the closed exterior and interior readings at the same predicted
point. The integer jump is the difference of the two threshold bits.
Every nonzero jump places the actual parameter before the first end.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Real Test

variable {γ : ℝ → ℂ} {a : Sectors γ} {b : ℝ} {z : Plane}

def pred (γ : ℝ → ℂ) := atPair γ Test.G.Z

def r (a : Sectors γ) := a.ρ ∘ pred γ

def threshold (n : ℤ) : ℤ := if 1 ≤ n then 1 else 0

def minus (a : Sectors γ) (z : Plane) := threshold (near (Test.G.level a z))

def plus (a : Sectors γ) (z : Plane) := threshold (near (Test.G.inside a z))

def charge (a : Sectors γ) (z : Plane) := minus a z - plus a z

theorem ratio (γ : ℝ → ℂ) (z : Plane) :
    dist (pred γ z) (γ z.2) = (√2)⁻¹ * dist (γ z.1) (γ z.2) := by
  let U := γ z.1
  let V := γ z.2
  have e : pred γ z - V = (Complex.I-1) * (V-U)/2 := by
    change U+(1+Complex.I)*(V-U)/2-V = _
    ring
  have s : ‖Complex.I-1‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _),← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    norm_num
  change dist (pred γ z) V = _ * dist U V
  rw [dist_comm U V,dist_eq_norm_sub,e,dist_eq_norm_sub,norm_div,norm_mul,s,Complex.norm_ofNat]
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [← div_eq_inv_mul,div_eq_div_iff (by norm_num) (by positivity)]
  linear_combination ‖V-U‖ * q

structure Short (a : Sectors γ) (b : ℝ) : Prop where
  size : 0 < b
  small : b ≤ 1/4
  close : ∀ z ∈ band b, r a z ≤ 0 → ∃ n : ℤ, |Test.G.level a z - n| < 1/4

theorem some_short (h : Calibrated a) : ∃ b, Short a b := by
  obtain ⟨s,hs,close⟩ := a.collar h.compact h.alpha_cont (show (0:ℝ) < 1/4 by norm_num)
  obtain ⟨u,hu,m⟩ := h.small hs
  refine ⟨min u (1/4),lt_min hu (by norm_num),min_le_right ..,?_⟩
  intro z hz l
  have d := band_mono (min_le_right ..) hz
  have ne := h.ne d.1 (d.2.trans (by norm_num))
  exact close (Test.G.shot (mem_range_self _) (mem_range_self _) ne) l
    ((Test.G.distance _ _).trans_lt (m z (band_mono (min_le_left ..) hz)))

private theorem restricted_bit (U : Set Plane) (P : Plane → Prop) (u : Plane → ℤ)
    (c : ContinuousOn (fun z : U => u z) {z | P z}) :
    ContinuousOn (fun z => threshold (u z)) {z ∈ U | P z} := by
  have ct : Continuous threshold := continuous_of_discreteTopology
  let f : {z ∈ U | P z} → U := fun z => ⟨z.val,z.property.1⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  have h := ct.comp (c.comp_continuous cf (fun z => z.property.2))
  exact continuousOn_iff_continuous_restrict.mpr h

namespace Short
variable (s : Short a b) (h : Calibrated a)
include s h

theorem apart (z : Plane) (m : z ∈ band b) : γ z.1 ≠ γ z.2 :=
  h.ne m.1 (m.2.trans_le (s.small.trans (by norm_num)))

theorem data :
    Data (fun z : band b => r a z) (fun z => near (Test.G.level a z))
      (fun z => near (Test.G.inside a z)) := by
  let x := fun z : Unit × band b => z.2.val
  have cx : Continuous x := continuous_subtype_val.comp continuous_snd
  obtain ⟨u,v,w,_⟩ := Test.G.continuous h.cont
  exact (a.reading (σ := Test.G.sign) (s := ()) (show (0:ℝ) < 1/4 by norm_num)
    (by norm_num) (u.comp cx) (v.comp cx) (w.comp cx)
    (fun y => Test.G.shot (mem_range_self _) (mem_range_self _) (s.apart h _ y.2.property))
    (fun y => Test.G.short h (by norm_num) (band_mono s.small y.property))
    (fun y => s.close _ y.property)).data

theorem bits :
    ContinuousOn (minus a) {z ∈ band b | r a z ≤ 0} ∧
    ContinuousOn (plus a) {z ∈ band b | 0 ≤ r a z} := by
  exact ⟨restricted_bit (band b) (fun z => r a z ≤ 0) (fun z => near (Test.G.level a z)) (s.data h).high,
    restricted_bit (band b) (fun z => 0 ≤ r a z) (fun z => near (Test.G.inside a z)) (s.data h).low⟩

theorem selected (m : z ∈ band b) (e : r a z = 0) (j : charge a z ≠ 0) :
    Test.G.inside a z = 0 ∧ 3/4 < Test.G.span a z := by
  have t : near (Test.G.level a z) = near (Test.G.inside a z) ∨
      near (Test.G.level a z) = near (Test.G.inside a z) + 1 :=
    (s.data h).jump ⟨z,m⟩ e
  have f := Test.G.shot (mem_range_self _) (mem_range_self _) (s.apart h z m)
  have l : near (Test.G.level a z) = 1 ∧ near (Test.G.inside a z) = 0 := by
    unfold charge minus plus threshold at j
    split_ifs at j <;> omega
  have i : Test.G.inside a z = 0 := by
    obtain ⟨n,hn⟩ := a.integral f e.ge
    change Test.G.inside a z = (n : ℝ) at hn
    have hn' := near_eq (a := Test.G.inside a z) (j := n)
      (show (1:ℝ)/4 < 1/2 by norm_num) (by rw [hn]; norm_num)
    rw [hn,← hn',l.2,Int.cast_zero]
  have eq : Test.G.level a z - Test.G.inside a z = Test.G.span a z := a.diff f e
  obtain ⟨n,hn⟩ := s.close z m e.le
  have a₀ := near_eq (show (1:ℝ)/4 < 1/2 by norm_num) hn
  rw [← a₀,l.1,Int.cast_one] at hn
  exact ⟨i, by linarith [(abs_lt.mp hn).1]⟩

end Short
end SquarePeg.SidePasting.Diagonal
