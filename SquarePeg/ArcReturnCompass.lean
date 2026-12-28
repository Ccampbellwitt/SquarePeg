import SquarePeg.ArcReturnCarrier
/-! Each of four sign choices occurs on the very same connected
fixed-length set, with both types of three-contact limit. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {l : PairSpace → ℝ}
  {t : ℝ} {b : Bool} {C : Set PairSpace}

def signOf (j : Bool) : ℝ := if j then 1 else -1

theorem read_signs {p : PairSpace} (n : tilt γ ρ l p ≠ 0) (j k : Bool)
    (e : bearing (tilt γ ρ l p) = bearing ((signOf j : ℂ) + (signOf k : ℂ)*Complex.I)) :
    0 < signOf j * fy γ ρ p ∧ 0 < signOf k * fq γ ρ p ∧
      exp (l p) * (signOf j * fy γ ρ p) = signOf k * fq γ ρ p := by
  let w : ℂ := (signOf j : ℂ) + (signOf k : ℂ)*Complex.I
  have id : (↑‖w‖ : ℂ) * tilt γ ρ l p = (↑‖tilt γ ρ l p‖ : ℂ) * w := by
    have h := Exchange.radial (tilt γ ρ l p)
    rw [e] at h
    nth_rw 1 [← h]
    rw [mul_left_comm,Exchange.radial]
  have r : ‖w‖ * (exp (l p) * fy γ ρ p) = ‖tilt γ ρ l p‖ * signOf j := by
    simpa [w,tilt] using congrArg Complex.re id
  have i : ‖w‖ * fq γ ρ p = ‖tilt γ ρ l p‖ * signOf k := by
    simpa [w,tilt] using congrArg Complex.im id
  have a : 0 < ‖w‖ := norm_pos_iff.mpr (by
    intro z
    have q := congrArg Complex.re z
    cases j <;> simp [w,signOf] at q)
  have v : 0 < ‖tilt γ ρ l p‖ := norm_pos_iff.mpr n
  have u1 : ‖w‖ * (exp (l p) * (signOf j * fy γ ρ p)) = ‖tilt γ ρ l p‖ := by
    cases j <;> simp [signOf] at r ⊢ <;> linarith
  have u2 : ‖w‖ * (signOf k * fq γ ρ p) = ‖tilt γ ρ l p‖ := by
    cases k <;> simp [signOf] at i ⊢ <;> linarith
  have m := pos_of_mul_pos_right (u1.symm ▸ v : 0 < ‖w‖ *
    (exp (l p) * (signOf j * fy γ ρ p))) a.le
  exact ⟨pos_of_mul_pos_right m (exp_pos _).le,
    pos_of_mul_pos_right (u2.symm ▸ v : 0 < ‖w‖ * (signOf k * fq γ ρ p)) a.le,
    mul_left_cancel₀ a.ne' (u1.trans u2.symm)⟩

theorem Carrier.prescribe (h : Carrier γ ρ t b C) (tp : 0 < t)
    (c : Continuous γ) (inj : Function.Injective γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (j k : Bool) (cl : Continuous l) :
    ∃ p ∈ C, 0 < signOf j * fy γ ρ p ∧ 0 < signOf k * fq γ ρ p ∧
      exp (l p) * (signOf j * fy γ ρ p) = signOf k * fq γ ρ p := by
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp h.1
  have nz (p : ↥C) (w : PairSpace → ℝ) : tilt γ ρ w p.val ≠ 0 := by
    have u := (h.2.2.1 p.val p.property).1
    have off : p.val.1 ≠ p.val.2 := by
      intro e
      unfold chord at u
      rw [e,dist_self] at u
      exact tp.ne u
    exact tilt_ne inj bd miss off w
  let H := fun p : ℝ × ↥C => bearing (tilt γ ρ (fun t => p.1 * l t) p.2.val)
  have ch : Continuous H := by
    apply continuous_bearing (f := fun p : ℝ × ↥C => tilt γ ρ (fun t => p.1 * l t) p.2.val)
    · have cv : Continuous (fun p : ℝ × ↥C => p.2.val) := continuous_subtype_val.comp continuous_snd
      exact tilt_c c cr cv (continuous_fst.mul (cl.comp cv))
    exact fun p => nz p.2 _
  have e : Essential (∅ : Set ↥C) (fun p => H (1,p)) := by
    refine essential_homotopy h.2.2.2 H ch 0 1 ?_ (fun _ => rfl) (fun _ _ a => a.elim)
    intro p
    simp [H,phase,tilt,fy,fq,residual]
  let w : ℂ := (signOf j : ℂ) + (signOf k : ℂ)*Complex.I
  have ne : bearing w ≠ 1 := by
    intro bad
    have z := Exchange.radial w
    rw [bad,Circle.coe_one,mul_one] at z
    have q := congrArg Complex.im z
    cases k <;> simp [w,signOf] at q
  obtain ⟨p,a⟩ := RelativePhase.hit e (ch.comp (continuous_const.prodMk continuous_id))
    (fun _ d => d.elim) (bearing w) ne
  have g : bearing (tilt γ ρ l p.val) = bearing w := by simpa [H] using a
  exact ⟨p.val,p.property,read_signs (nz p l) j k g⟩

def Sector (γ : Circle → ℂ) (ρ : ℂ → ℝ) (C : Set PairSpace) (j k : Bool) :=
  {p ∈ C | 0 < signOf j * fy γ ρ p ∧ 0 < signOf k * fq γ ρ p}

def AllSectors (γ : Circle → ℂ) (ρ : ℂ → ℝ) (C : Set PairSpace) :=
  ∀ j k : Bool, AxisBridge (closure (Sector γ ρ C j k))
    (fun p => signOf j * fy γ ρ p) (fun p => signOf k * fq γ ρ p)

theorem Carrier.sectors (h : Carrier γ ρ t b C) (tp : 0 < t)
    (c : Continuous γ) (inj : Function.Injective γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ)) :
    AllSectors γ ρ C := by
  intro j k
  have cf := (continuous_const (y := signOf j)).mul (values_c c cr).1
  have cg := (continuous_const (y := signOf k)).mul (values_c c cr).2
  apply axis_bridge isClosed_closure.isCompact cf cg
  · have sub : closure (Sector γ ρ C j k) ⊆
        {p | 0 ≤ signOf j * fy γ ρ p ∧ 0 ≤ signOf k * fq γ ρ p} := by
      exact closure_minimal (fun p a => ⟨a.2.1.le,a.2.2.le⟩)
        ((isClosed_le continuous_const cf).inter (isClosed_le continuous_const cg))
    exact fun p a => sub a
  intro l cl
  obtain ⟨p,a,d,f,e⟩ := h.prescribe tp c inj cr bd miss j k cl
  exact ⟨p,subset_closure (show p ∈ Sector γ ρ C j k from ⟨a,d,f⟩),e⟩

theorem all_small_lengths (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → ∀ b : Bool,
      ∃ C, Carrier γ ρ t b C ∧ AllSectors γ ρ C := by
  let D := fun z => dist (γ z) (γ (rot z (1/2)))
  have cd : Continuous D := c.dist (c.comp (rot_c continuous_id continuous_const))
  obtain ⟨z,_,low⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty cd.continuousOn
  have dp : 0 < D z := dist_pos.mpr (inj.ne (rot_ne z
    (by constructor <;> norm_num : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1)).symm)
  refine ⟨D z,dp,?_⟩
  intro t p l b
  obtain ⟨C,h⟩ := fixed_length_carrier c cr bd miss wrap p (fun w => l.trans (low (mem_univ w))) b
  exact ⟨C,h,h.sectors p c inj cr bd miss⟩
end SquarePeg.ArcReturn
