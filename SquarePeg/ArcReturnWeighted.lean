import SquarePeg.ArcReturnBridge

/-! Tilt one coordinate by a continuous positive weight on the pair. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence Filter
open scoped Topology
abbrev PairSpace := Circle × Circle
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {l : PairSpace → ℝ}

def fy (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : PairSpace) :=
  ρ (third (γ p.1) (γ p.2))
def fq (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : PairSpace) :=
  ρ (fourth (γ p.1) (γ p.2))

theorem values_c (c : Continuous γ) (cr : Continuous ρ) :
    Continuous (fy γ ρ) ∧ Continuous (fq γ ρ) := by
  have e := (continuous_const (y := Complex.I)).mul
    ((c.comp (continuous_snd (X := Circle))).sub (c.comp continuous_fst))
  exact ⟨cr.comp ((c.comp continuous_fst).add e),cr.comp ((c.comp continuous_snd).add e)⟩

def tilt (γ : Circle → ℂ) (ρ : ℂ → ℝ) (l : PairSpace → ℝ) (p : PairSpace) : ℂ :=
  ((exp (l p) * fy γ ρ p : ℝ) : ℂ) + (fq γ ρ p : ℂ) * Complex.I

theorem tilt_c {X : Type*} [TopologicalSpace X] (c : Continuous γ) (cr : Continuous ρ)
    {a : X → PairSpace} (ca : Continuous a) {w : X → ℝ} (cw : Continuous w) :
    Continuous (fun x => ((exp (w x) * fy γ ρ (a x) : ℝ) : ℂ) +
      (fq γ ρ (a x) : ℂ) * Complex.I) := by
  obtain ⟨u,v⟩ := values_c c cr
  exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp cw).mul
    (u.comp ca))).add ((Complex.continuous_ofReal.comp (v.comp ca)).mul continuous_const)

theorem tilt_ne (inj : Function.Injective γ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) {p : PairSpace} (off : p.1 ≠ p.2)
    (l : PairSpace → ℝ) : tilt γ ρ l p ≠ 0 := by
  intro e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [tilt,fy,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.zero_re] at a
  replace a := (mul_eq_zero.mp a).resolve_left (Real.exp_ne_zero _)
  simp [tilt,fq] at b
  exact miss (exact_corner (mem_range_self _) (mem_range_self _) (inj.ne off).symm
    ((bd _).mp a) ((bd _).mp b))

theorem tilt_essential (c : Continuous γ) (inj : Function.Injective γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (cl : Continuous l) :
    RelativePhase.Essential ∅ (fun z => bearing (tilt γ ρ l (z,rot z (1/2)))) := by
  let a := fun p : ℝ × Circle => (p.2,rot p.2 (1/2))
  have ca : Continuous a := continuous_snd.prodMk (rot_c continuous_snd continuous_const)
  let H := fun p : ℝ × Circle => bearing (tilt γ ρ (fun t => p.1 * l t) (a p))
  have ch : Continuous H := by
    apply continuous_bearing (f := fun p : ℝ × Circle => tilt γ ρ (fun t => p.1 * l t) (a p))
    · exact tilt_c c cr ca (continuous_fst.mul (cl.comp ca))
    intro p
    exact tilt_ne inj bd miss (p := a p)
      (rot_ne p.2 (by constructor <;> norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)).symm _
  refine RelativePhase.essential_homotopy wrap H ch 0 1 ?_ ?_ (fun _ _ e => e.elim)
  · intro x
    simp [H,a,tilt,fy,fq,test,residual]
  intro x
  simp [H,a]

theorem read_tilt {p : PairSpace} (n : tilt γ ρ l p ≠ 0)
    (e : bearing (tilt γ ρ l p) = positiveRay 1) :
    Inner ρ (exp (l p)) (γ p.1) (γ p.2) := by
  let w := 1+((1:ℝ):ℂ)*Complex.I
  have id : (↑‖w‖ : ℂ) * tilt γ ρ l p = (↑‖tilt γ ρ l p‖ : ℂ) * w := by
    have h := Exchange.radial (tilt γ ρ l p)
    rw [e,positiveRay] at h
    nth_rw 1 [← h]
    rw [mul_left_comm,Exchange.radial]
  have r : ‖w‖ * (exp (l p) * fy γ ρ p) = ‖tilt γ ρ l p‖ := by
    simpa [w,tilt] using congrArg Complex.re id
  have i : ‖w‖ * fq γ ρ p = ‖tilt γ ρ l p‖ := by
    simpa [w,tilt] using congrArg Complex.im id
  have a : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro z
    simpa [w] using congrArg Complex.re z)
  have t : 0 < ‖tilt γ ρ l p‖ := norm_pos_iff.mpr n
  have g : 0 < fq γ ρ p := pos_of_mul_pos_right (i.symm ▸ t : 0 < ‖w‖ * fq γ ρ p) a.le
  have eq := mul_left_cancel₀ a.ne' (i.trans r.symm)
  exact ⟨pos_of_mul_pos_right (eq ▸ g : 0 < exp (l p) * fy γ ρ p) (exp_pos _).le,g,eq⟩

end SquarePeg.ArcReturn
