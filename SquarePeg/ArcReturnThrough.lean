import SquarePeg.ArcReturnFront
/-! A chord through any given interior point. The true angular change
is used, with no monotonicity assumption on the polar angle. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {l : PairSpace → ℝ} {C : Set PairSpace} {O : ℂ}

theorem PhaseSet.prescribe (h : PhaseSet γ ρ C)
    (c : Continuous γ) (inj : Function.Injective γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (j k : Bool) (cl : Continuous l) :
    ∃ p ∈ C, 0 < signOf j * fy γ ρ p ∧ 0 < signOf k * fq γ ρ p ∧
      exp (l p) * (signOf j * fy γ ρ p) = signOf k * fq γ ρ p := by
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp h.1
  have nz (p : ↥C) (w : PairSpace → ℝ) : tilt γ ρ w p.val ≠ 0 := by
    have off := h.2.2.1 p.val p.property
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

theorem PhaseSet.sectors (h : PhaseSet γ ρ C)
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
  obtain ⟨p,a,d,f,e⟩ := h.prescribe c inj cr bd miss j k cl
  exact ⟨p,subset_closure (show p ∈ Sector γ ρ C j k from ⟨a,d,f⟩),e⟩

def Through (γ : Circle → ℂ) (O : ℂ) (p : PairSpace) :=
  ∃ a : ℝ, 1 < a ∧ γ p.2 = γ p.1 + (a:ℂ)*(O-γ p.1)

theorem through_carrier (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) :
    ∃ C, PhaseSet γ ρ C ∧ (∀ p ∈ C, Through γ O p) ∧ AllSectors γ ρ C := by
  have off : O ∉ range γ := fun e => o.ne' ((bd _).mpr e)
  let L := fun p : ℝ × Circle => turn γ p.2 O p.1 - π
  have cl : Continuous L := (turn_c c continuous_snd continuous_const continuous_fst
    (fun _ => off)).sub continuous_const
  have lo (z : Circle) : L (0,z) < 0 := by simp [L,turn,Mirror.change_const,pi_pos]
  have hi (z : Circle) : 0 < L (1,z) := by
    change 0 < turn γ z O 1 - π
    rw [pos O o z]
    linarith [pi_pos]
  obtain ⟨C,k,h⟩ := front c inj cr bd miss wrap cl lo hi
  refine ⟨C,k,?_,k.sectors c inj cr bd miss⟩
  intro p hp
  obtain ⟨v,_,eq,g⟩ := h p hp
  have a : turn γ p.1 O v = π := sub_eq_zero.mp g
  have n (w : Circle) : O ≠ γ w := fun e => off ⟨w,e.symm⟩
  apply beyond (n p.1) (n p.2)
  rw [eq,← turn_exp c off,a]

theorem through_inward (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) :
    ∃ p : PairSpace, Through γ O p ∧ Inner ρ 1 (γ p.1) (γ p.2) := by
  obtain ⟨C,k,h,_⟩ := through_carrier c inj cr pos bd miss wrap o
  obtain ⟨p,hp,i,j,e⟩ := k.prescribe c inj cr bd miss true true
    (continuous_const (y := (0:ℝ)))
  simp only [signOf,if_true,one_mul,exp_zero] at i j e
  exact ⟨p,h _ hp,i,j,by rw [one_mul]; exact e.symm⟩

theorem through_length {p : PairSpace} (h : Through γ O p) :
    chord γ p = ‖O-γ p.1‖ + ‖O-γ p.2‖ := by
  obtain ⟨a,ha,e⟩ := h
  have u : γ p.2 - γ p.1 = (a:ℂ)*(O-γ p.1) := by rw [e]; ring
  have v : O-γ p.2 = -((↑(a-1):ℂ)*(O-γ p.1)) := by rw [e,Complex.ofReal_sub]; push_cast; ring
  rw [chord,dist_comm,dist_eq_norm,u,v,norm_neg,norm_mul,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (show 0 < a by linarith),abs_of_pos (by linarith : 0 < a-1)]
  ring
end SquarePeg.ArcReturn
