import SquarePeg.TransportTogether

/-! Both comparison returns come from one preconnected set of genuine parents. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {d : ℝ}

open SidePasting.Test

abbrev Triple := ℝ × ℝ × ℝ

def upper (t : Triple) : Plane := (t.2.2,t.1)
def lower (t : Triple) : Plane := (t.2.1,t.2.2+1)

def Parents (a : Sectors γ) (T : Set Triple) :=
  IsPreconnected T ∧ ∀ t ∈ T,
    (t.2.2 < t.1 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2+1) ∧
    γ t.2.1 - γ t.2.2 = Complex.I * (γ t.1 - γ t.2.2) ∧
    0 < a.ρ (γ t.1 + γ t.2.1 - γ t.2.2)

variable {T : Set Triple} {b c r s : ℝ}

theorem Parents.both (p : Parents a T) (h : Calibrated a)
    (m : (b,c,d) ∈ T) (n : (r,s,d) ∈ T) :
    Joined F a (d,b) (d,r) d (upper '' T) ∧
    Joined E a (c,d+1) (s,d+1) d (lower '' T) := by
  have u : Continuous upper := (continuous_snd.comp continuous_snd).prodMk continuous_fst
  have v : Continuous lower := (continuous_fst.comp continuous_snd).prodMk
    ((continuous_snd.comp continuous_snd).add continuous_const)
  constructor
  · refine ⟨p.1.image upper u.continuousOn,?_,?_,⟨_,m,rfl⟩,⟨_,n,rfl⟩,
      by norm_num [base,sign],by norm_num [base,sign]⟩
    · rintro _ ⟨x,k,rfl⟩
      obtain ⟨i,j,l⟩ := (p.2 x k).1
      simp only [upper,band,mem_setOf_eq]
      constructor <;> linarith
    rintro _ ⟨x,k,rfl⟩
    obtain ⟨_,g,l⟩ := p.2 x k
    simp only [prediction,atPair,Z,upper]
    rwa [← g,← add_sub_assoc]
  refine ⟨p.1.image lower v.continuousOn,?_,?_,⟨_,m,rfl⟩,⟨_,n,rfl⟩,
    by norm_num [base,sign],by norm_num [base,sign]⟩
  · rintro _ ⟨x,k,rfl⟩
    obtain ⟨i,j,l⟩ := (p.2 x k).1
    simp only [lower,band,mem_setOf_eq]
    constructor <;> linarith
  rintro _ ⟨x,k,rfl⟩
  obtain ⟨_,g,l⟩ := p.2 x k
  have e : Complex.I * (γ x.2.2 - γ x.2.1) = γ x.1 - γ x.2.2 := by
    rw [← neg_sub (γ x.2.1),g,mul_neg,← mul_assoc,Complex.I_mul_I]
    ring
  simp only [prediction,atPair,Z,lower,h.periodic _,e]
  rwa [← add_sub_assoc,add_comm]

end SquarePeg.Transport
