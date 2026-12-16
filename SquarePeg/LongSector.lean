import SquarePeg.OrderedAxes
import SquarePeg.SixRows

/-!
# Ordered contacts up to the circumcircle

One residual moves only where the other is positive. This preserves
short contacts and moves the long-sector equation continuously from a
unit circle to the square circumcircle. The selection is joint in the
parent and the deformation parameter.
-/

noncomputable section
namespace SquarePeg.ExtraCircle
open Set
open scoped unitInterval

variable {T : Type*}

/-- The same connected set realizes every parent at every pencil
parameter. In the second case one mark stays fixed in its unit-circle
test while the other satisfies a linear combination of the two powers.
The predicate H locates that moving mark at the final parameter. -/
def Sweep [TopologicalSpace T] (front : Bool) (f g : T × I → ℝ)
    (H : T × I → Prop) : Prop :=
  ∃ S : Set ((T × I) × I × I), IsCompact S ∧ IsConnected S ∧
    Prod.fst '' S = univ ∧
    (∀ p ∈ S, 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ p.2.2 < 1) ∧
    ((∀ p ∈ S, g (p.1.1,p.2.1) = 0 ∧ f (p.1.1,p.2.1) < 0 ∧
        f (p.1.1,p.2.2) = 0 ∧ g (p.1.1,p.2.2) < 0) ∨
     (∀ p ∈ S,
        let a := (p.1.1,p.2.1)
        let b := (p.1.1,p.2.2)
        0 < g a ∧ 0 < f b ∧
        (if front then f a + p.1.2.val * g a = 0 ∧ g b = 0
         else f a = 0 ∧ g b + p.1.2.val * f b = 0) ∧
        (p.1.2 = 1 → H (if front then a else b))))

variable [MetricSpace T] [CompactSpace T] [ConnectedSpace T]
    {f g : T × I → ℝ} {H : T × I → Prop}

private theorem bound {a b : ℝ} (hb : 0 < b) (h : a + b < 0) (s : I) :
    a + s.val * max b 0 < 0 := by
  rw [max_eq_left hb.le]
  linarith [mul_le_mul_of_nonneg_right s.property.2 hb.le]

/-- Move the second power. The sum is negative at the final endpoint. -/
theorem pencil_end (cf : Continuous f) (cg : Continuous g)
    (start : ∀ t, f (t,0) < 0 ∧ 0 < g (t,0))
    (finish : ∀ t, 0 < f (t,1) ∧ g (t,1) < 0)
    (nz : ∀ z, f z ≠ 0 ∨ g z ≠ 0)
    (ending : ∀ t, f (t,1) + g (t,1) < 0)
    (terminal : ∀ z, 0 < f z → f z + g z = 0 → H z) :
    Sweep false f g H := by
  let F := fun z : (T × I) × I => f (z.1.1,z.2)
  let G := fun z : (T × I) × I => g (z.1.1,z.2) + z.1.2.val * max (F z) 0
  have cF : Continuous F := by unfold F; fun_prop
  have cG : Continuous G := by unfold G; fun_prop
  have h0 (z) : F (z,0) < 0 ∧ 0 < G (z,0) := by
    refine ⟨(start z.1).1,?_⟩
    simp only [G,F,max_eq_right (start z.1).1.le,mul_zero,add_zero]
    exact (start z.1).2
  have h1 (z) : 0 < F (z,1) ∧ G (z,1) < 0 :=
    ⟨(finish z.1).1, bound (finish z.1).1 (by rw [add_comm]; exact ending _) z.2⟩
  have nonzero (z) : F z ≠ 0 ∨ G z ≠ 0 := by
    by_cases h : F z = 0
    · right
      simpa only [G,h,max_self,mul_zero,add_zero] using (nz (z.1.1,z.2)).resolve_left
        (not_not.mpr h)
    exact .inl h
  obtain ⟨S,k,c,full,ord,h⟩ := ordered_axes cF cG h0 h1 nonzero
  refine ⟨S,k,c,full,ord,?_⟩
  rcases h with h|h
  · left
    intro p hp
    obtain ⟨a,b,d,e⟩ := h p hp
    simp only [G,max_eq_right b.le,d,max_self,mul_zero,add_zero] at a e
    exact ⟨a,b,d,e⟩
  · right
    intro p hp
    obtain ⟨a,b,d,e⟩ := h p hp
    simp only [G,a,max_self,mul_zero,add_zero] at b
    simp only [G,max_eq_left e.le] at d
    refine ⟨b,e,by simpa only [Bool.false_eq_true,↓reduceIte] using And.intro a d,?_⟩
    intro last
    rw [last,show (1:I).val = (1:ℝ) from rfl,one_mul,add_comm] at d
    exact terminal _ e d

/-- Move the first power. The sum is negative at the initial endpoint. -/
theorem pencil_start (cf : Continuous f) (cg : Continuous g)
    (start : ∀ t, f (t,0) < 0 ∧ 0 < g (t,0))
    (finish : ∀ t, 0 < f (t,1) ∧ g (t,1) < 0)
    (nz : ∀ z, f z ≠ 0 ∨ g z ≠ 0)
    (beginning : ∀ t, f (t,0) + g (t,0) < 0)
    (terminal : ∀ z, 0 < g z → f z + g z = 0 → H z) :
    Sweep true f g H := by
  let G := fun z : (T × I) × I => g (z.1.1,z.2)
  let F := fun z : (T × I) × I => f (z.1.1,z.2) + z.1.2.val * max (G z) 0
  have cG : Continuous G := by unfold G; fun_prop
  have cF : Continuous F := by unfold F; fun_prop
  have h0 (z) : F (z,0) < 0 ∧ 0 < G (z,0) :=
    ⟨bound (start z.1).2 (beginning z.1) z.2,(start z.1).2⟩
  have h1 (z) : 0 < F (z,1) ∧ G (z,1) < 0 := by
    refine ⟨?_,(finish z.1).2⟩
    simp only [F,G,max_eq_right (finish z.1).2.le,mul_zero,add_zero]
    exact (finish z.1).1
  have nonzero (z) : F z ≠ 0 ∨ G z ≠ 0 := by
    by_cases h : G z = 0
    · left
      simpa only [F,h,max_self,mul_zero,add_zero] using (nz (z.1.1,z.2)).resolve_right
        (not_not.mpr h)
    exact .inr h
  obtain ⟨S,k,c,full,ord,h⟩ := ordered_axes cF cG h0 h1 nonzero
  refine ⟨S,k,c,full,ord,?_⟩
  rcases h with h|h
  · left
    intro p hp
    obtain ⟨a,b,d,e⟩ := h p hp
    simp only [F,a,max_eq_right e.le,max_self,mul_zero,add_zero] at b d
    exact ⟨a,b,d,e⟩
  · right
    intro p hp
    obtain ⟨a,b,d,e⟩ := h p hp
    simp only [F,d,max_self,mul_zero,add_zero] at e
    simp only [F,max_eq_left b.le] at a
    refine ⟨b,e,by simpa only [↓reduceIte] using And.intro a d,?_⟩
    intro last
    rw [last,show (1:I).val = (1:ℝ) from rfl,one_mul] at a
    exact terminal _ b a


variable {Z : T × I → ℂ} {x : T → ℝ}

/-- DX. In the long alternative the second mark reaches the open
semicircle BC on the side containing P. -/
theorem sweepDX (cz : Continuous Z) (hx : ∀ t, x t ∈ Ioo 0 1)
    (start : ∀ t, Z (t,0) = 1 + Complex.I)
    (finish : ∀ t, Z (t,1) = (x t : ℂ))
    (avoid : ∀ z, Z z ≠ Complex.I ∧ Z z ≠ 1) :
    Sweep false (fun z => Six.power (Z z) (1 + Complex.I)) (fun z => Six.power (Z z) 0)
      (fun z => (Z z).re^2 + (Z z).im^2 = (Z z).re + (Z z).im ∧
        (Z z).re + (Z z).im < 1) := by
  apply pencil_end (Six.power_cont cz _) (Six.power_cont cz _)
    (fun t => by rw [start t]; exact Six.power_startDX)
    (fun t => by rw [finish t]; exact Six.power_endDX (hx t))
    (fun z => Six.power_nzDX (avoid z))
    (fun t => by rw [finish t]; exact Six.power_sumDX (hx t))
  intro z h e
  have eq := (Six.power_sum_zero_DX _).mp e
  refine ⟨eq,?_⟩
  simp [Six.power_coords] at h
  linarith

/-- XB. In the long alternative the first mark reaches the open
semicircle PD on the side containing C. -/
theorem sweepXB (cz : Continuous Z) (hx : ∀ t, x t ∈ Ioo 0 1)
    (start : ∀ t, Z (t,0) = (x t : ℂ))
    (finish : ∀ t, Z (t,1) = Complex.I)
    (avoid : ∀ z, Z z ≠ 0 ∧ Z z ≠ 1 + Complex.I) :
    Sweep true (fun z => Six.power (Z z) 1) (fun z => Six.power (Z z) Complex.I)
      (fun z => (Z z).re^2 + (Z z).im^2 = (Z z).re + (Z z).im ∧
        (Z z).im < (Z z).re) := by
  apply pencil_start (Six.power_cont cz _) (Six.power_cont cz _)
    (fun t => by rw [start t]; exact Six.power_startXB (hx t))
    (fun t => by rw [finish t]; exact Six.power_endXB)
    (fun z => Six.power_nzXB (avoid z))
    (fun t => by rw [start t]; exact Six.power_sumXB (hx t))
  intro z h e
  have eq := (Six.power_sum_zero_XB _).mp e
  refine ⟨eq,?_⟩
  simp [Six.power_coords] at h
  linarith

end SquarePeg.ExtraCircle
