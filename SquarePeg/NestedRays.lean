import SquarePeg.NestedFar

/-! A compact connected set of hits projects onto every starting reading for arbitrary continuous outward rays. -/
noncomputable section
namespace SquarePeg.Nested
open Set Exchange
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]
  {K : Set ℂ} {g : X → ℂ}

variable [CompactSpace X] {w : X → ℂ}

def ray (g w : X → ℂ) (b : ℝ) (v : X × I) : ℂ :=
  g v.1 + ↑((v.2 : ℝ)*b) * w v.1

omit [ConnectedSpace X] [CompactSpace X] in
theorem ray_cont (h : Continuous g) (t : Continuous w) (b : ℝ) :
    Continuous (ray g w b) :=
  (h.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp
      ((continuous_subtype_val.comp continuous_snd).mul continuous_const)).mul
        (t.comp continuous_fst))

theorem rays (k : IsCompact K) (c : IsConnected K) (r : ∀ x ∈ K, 0 ≤ x.re)
    (h : Continuous g) (right : ∀ x, 0 ≤ (g x).re) (u : ∀ x, g x ∉ K)
    {a : X} (m : Wall K (g a))
    (t : Continuous w) (d : ∀ x, 0 ≤ (w x).re) (n : ∀ x, w x ≠ 0) :
    ∃ b > 0, ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ v ∈ S, ray g w b v ∈ K ∧ 0 < (v.2 : ℝ)) ∧
      ∀ x, ∃ y, (x,y) ∈ S := by
  obtain ⟨N,L⟩ := far k c h t d n
  obtain ⟨b,p,l,f,cf,neg,pos,zero⟩ := distance k c r h right u m N
  let B := fun v : X × I => g v.1 + (b:ℂ) * blend w v
  have cb : Continuous B := (h.comp continuous_fst).add (continuous_const.mul (blend_cont t))
  have j (v) : 0 ≤ (B v).re := by
    simpa [B,Complex.mul_re] using add_nonneg (right v.1) (mul_nonneg p.le (blend_pos d v))
  have nz (v) : f (B v) ≠ 0 := fun e => L b l p v (zero _ (j v) e)
  have ir := SidePasting.fixed_sign isConnected_univ (cf.comp cb).continuousOn (fun x _ => nz x)
  have e (x) : 0 < f (ray g w b (x,1)) := by
    have p₀ : 0 < f (B (x,0)) := by simpa [B,blend] using pos x
    have b₁ := ir.resolve_left (fun z => not_lt.mpr p₀.le (z (x,0) (mem_univ _)))
    simpa [B,blend,ray] using b₁ (x,1) (mem_univ _)
  obtain ⟨S,o,i,v,z⟩ := continuum_projection _ (cf.comp (ray_cont h t b)) 0 1
    (fun x => by simpa [ray] using neg x) e
  refine ⟨b,p,S,o,i,?_,z⟩
  intro y q
  have a₀ : 0 ≤ (ray g w b y).re := by
    simpa [ray,Complex.mul_re] using add_nonneg (right y.1)
      (mul_nonneg (mul_nonneg y.2.property.1 p.le) (d y.1))
  have a₁ := zero _ a₀ (v y q)
  refine ⟨a₁,lt_of_le_of_ne y.2.property.1 ?_⟩
  intro k
  apply u y.1
  simpa [ray,← k] using a₁

end SquarePeg.Nested
