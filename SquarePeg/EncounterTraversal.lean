import SquarePeg.EncounterRead

/-! Pass from the two charts to one periodic traversal angle. -/
noncomputable section
namespace SquarePeg.Encounter
open Real Set AlignedIncidence
open scoped ComplexConjugate unitInterval

def argTurn (q : ℂ) := Complex.arg q / (2*π)

theorem spin_argTurn (q : ℂ) : Spin q (argTurn q) := by
  apply Spin.of_bearing
  rw [argTurn,mul_div_cancel₀ _ two_pi_pos.ne']
  rfl

private theorem rescale {Z p q : ℂ} (m : p ≠ 0) (n : q ≠ 0) :
    (Z / p - 1) * conj (Z / q - 1) * (p*conj q) = cross p q Z := by
  rw [mul_mul_mul_comm,← map_mul,sub_mul (Z / p) 1 p,sub_mul (Z / q) 1 q,
    div_mul_cancel₀ _ m,div_mul_cancel₀ _ n,
    one_mul,one_mul]
  rfl

namespace Frame.Calibrated
variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)} (d : F.Calibrated H)

def angle (x : F.upper H) (s : ℝ) :=
  d.β x s + -d.δ x s + argTurn (P * conj (P * F.R x))

theorem spin (x : F.upper H) (s) :
    Spin (cross P (P*F.R x) (F.shape x s)) (d.angle x s) := by
  rw [← rescale P_ne (mul_ne_zero P_ne (F.R_ne x))]
  exact ((Spin.of_bearing (d.lb x s)).mul (Spin.of_bearing (d.ld x s)).star).mul
    (spin_argTurn _)

theorem difference (x : F.upper H) :
    d.angle x (F.middleR x) - d.angle x (F.lastC x) =
      d.readings.b x + d.readings.c x := by
  change _ = d.β x (F.middleR x) + d.δ x (F.lastC x)
  unfold angle
  rw [d.pd,(d.pb x).2]
  ring

theorem traversal (x : d.readings.band) :
    Traversal (F.shape x.val) (F.middleR x.val) (F.lastC x.val) (F.R x.val)
      (d.angle x.val) := by
  have k := d.readings.proper x
  have a := F.strict x.val.val k.1 k.2
  have o := F.order x.val.val.1.property
  have e : F.lastC x.val < F.middleR x.val + 1 :=
    o.2.trans ((F.turn_bound x.val).2)
  refine ⟨rfl,F.C x.val,a.2,e,((d.cb _).add (d.cd _).neg).add continuous_const,?_,?_⟩
  · unfold angle
    rw [d.periodB,d.periodD]
    ring
  intro s
  refine ⟨fun h => d.offB x.val s ?_, fun h => d.offD x.val s ?_, d.spin _ _⟩
  · rw [firstView,h,div_self P_ne]
  rw [secondView,h,div_self (mul_ne_zero P_ne (F.R_ne x.val))]

theorem two_arcs (x : d.readings.band) (side : Half (F.R x.val) (d.readings.b x.val)) :
    SegmentPair (F.shape x.val) (F.middleR x.val) (F.lastC x.val) (F.R x.val) := by
  have k := d.readings.proper x
  obtain ⟨a,b⟩ := F.shape_distinct (p := x.val.val) k.1 k.2
  obtain ⟨_,u,hu,v,hv,_,_,i,j⟩ := d.readings.contacts x (d.traversal x) a b
    (d.difference _) side
  exact ⟨u,hu,v,hv,i,j⟩

end Frame.Calibrated
end SquarePeg.Encounter
