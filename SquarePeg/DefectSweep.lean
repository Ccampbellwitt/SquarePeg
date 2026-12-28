import SquarePeg.DefectSector
import SquarePeg.Trapezoid
import SquarePeg.ForceComponent

/-!
# Connected sweep of directions of the midpoint difference

On the equal perpendicular diagonal locus, keep the same parameter
spacing and use the outer chord in short order. A moving midpoint
equation lets us prescribe a direction as a function of the tuple.
-/

noncomputable section
namespace SquarePeg.DefectSector
open Set ChartBundle InvariantFour BalancedContinuum BalancedCoverage GapSlice
  MovingDefect RayEscape RayShort Exchange Trapezoid ForceComponent
open scoped unitInterval

variable {γ : ℝ → ℂ} {β η c : ℝ} {q : Four}

theorem free_of_sector (hc : c < 1) (no : outer q ≠ 0)
    (ray : Ray q) (e : InSector c (defect q) (outer q)) : Free q := by
  have eq : ‖firstDiag q‖ ^ 2 = ‖secondDiag q‖ ^ 2 := sub_eq_zero.mp ray.1
  have dp : forward (firstDiag q) (secondDiag q) ≤ 0 := ray.2
  refine ⟨?_,?_,?_,sub_ne_zero.mp no⟩
  · intro h
    have o : outer q = secondDiag q := by rw [outer,secondDiag,h]
    have k : defect q = outer q - firstDiag q := by
      unfold defect outer firstDiag
      rw [h]
      ring
    rw [k,o] at e
    apply excludes hc e
    apply collision_bound (o ▸ no) eq.symm
    unfold forward at dp ⊢
    linarith only [dp]
  · intro h
    have k : defect q = outer q := by
      unfold defect outer
      rw [h]
      ring
    rw [k] at e
    have a := sq_pos_of_pos (norm_pos_iff.mpr no)
    rw [Complex.sq_norm,Complex.normSq_apply] at a
    have b : across (outer q) (outer q) = 0 := by unfold across; ring
    unfold InSector forward at e
    rw [b,abs_zero,mul_zero] at e
    linarith only [a,e]
  intro h
  have o : outer q = firstDiag q := by rw [outer,firstDiag,h]
  have k : defect q = outer q - secondDiag q := by
    unfold defect outer secondDiag
    rw [h]
    ring
  rw [k,o] at e
  exact excludes hc e (collision_bound (o ▸ no) eq dp)

def move (c : ℝ) (f : Four → I) (q : Four) :=
  defect q + request c (f q) * outer q

theorem move_cont (c : ℝ) {f : Four → I} (cf : Continuous f) : Continuous (move c f) :=
  continuous_defect.add (((request_cont c).comp cf).mul (by unfold outer; fun_prop))

def sectorSet (γ : ℝ → ℂ) (β η c : ℝ) :=
  {q | Short γ β η q ∧ q ∈ slots γ β ∧ shape q = 0 ∧ InSector c (defect q) (outer q)}

theorem compact_sector (D : ChartData γ) (β η c : ℝ) : IsCompact (sectorSet γ β η c) := by
  apply (RayShort.compact D β η).inter_right
  apply (compact_slots D β).isClosed.inter
  apply (isClosed_eq continuous_shape continuous_const).inter
  change IsClosed {q : Four | forward (defect q) (outer q) ≤ c * |across (defect q) (outer q)|}
  apply isClosed_le <;> simp only [forward,across,outer,defect] <;> fun_prop

theorem sector_ray (e : shape q = 0) : Ray q := by
  have h : 2 * dot q = 0 := congrArg Complex.im e
  exact ⟨congrArg Complex.re e,by linarith only [h]⟩

theorem nonzero_defect (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) (hq : q ∈ slots γ β) (eq : shape q = 0) :
    defect q ≠ 0 := by
  intro e
  have d : 2 * dot q = 0 := congrArg Complex.im eq
  exact hn (square_of_joint_zero (genuine_root D hb ⟨e,hq⟩).1
    (by linarith only [d]) (sector_ray eq).1)

def requested (c : ℝ) (q : Four) (u : I) (_ : I) : Prop :=
  ∃ t : I, defect q = (t.val:ℂ)*(defect q+request c u * outer q)

theorem requested_closed (D : ChartData γ) (β η c : ℝ) (f g : Four → I)
    (cf : Continuous f) (_ : Continuous g) :
    IsClosed {q ∈ sectorSet γ β η c | requested c q (f q) (g q)} := by
  have e : {q ∈ sectorSet γ β η c | requested c q (f q) (g q)} =
      sectorSet γ β η c ∩ locus γ β (move c f) := by
    ext q
    exact ⟨fun h => ⟨h.1,h.1.2.1,sector_ray h.1.2.2.1,h.2⟩,fun h => ⟨h.1,h.2.2.2⟩⟩
  rw [e]
  exact (compact_sector D β η c).isClosed.inter (RayEscape.compact D β (move_cont c cf)).isClosed

/-- One family answers every continuous direction request on the sector.
All its tuples have strict cyclic order and equal perpendicular diagonals. -/
theorem sweep (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (he : 0 < η) (hs : η < 1/4) :
    ∃ ε > (0:ℝ), ε ≤ 1 ∧ ∀ β ∈ Ioo (0:ℝ) ε, ∀ c : ℝ, c < 1 →
    ∃ S ⊆ sectorSet γ β η c, IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, Free q ∧ defect q ≠ 0) ∧
      ∀ f : Four → I, Continuous f → ∃ q ∈ S, ∃ m > (0:ℝ),
        defect q = (m:ℂ) * (request c (f q) * outer q) := by
  obtain ⟨ε,ep,eu,cross⟩ := RayPatch.crossing D hn he hs
  refine ⟨ε,ep,eu,?_⟩
  intro β hb c hc
  have hβ : β ∈ Ioo (0:ℝ) 1 := ⟨hb.1,hb.2.trans_le eu⟩
  have test : Forces (sectorSet γ β η c) (requested c) := by
    intro f g cf _
    obtain ⟨_,_,_,all,_,q,hq,exit⟩ := cross β hb (move c f) (move_cont c cf)
    obtain ⟨sh,slot,ray,t,e⟩ := all q hq
    have n := outer_ne D hb.1 hs sh
    have v := request_ne c (f q)
    obtain ⟨m,mp,k⟩ := forced_ray (t := t) n v e
    have sec := sector_of_ray mp k
    have eq : shape q = 0 := by
      rcases exit with bad|hit|stop
      · exact (bad (free_of_sector hc n ray sec)).elim
      · exact hit
      · have z := mul_ne_zero v n
        simp [move,z] at stop
    exact ⟨q,⟨sh,slot,eq,sec⟩,t,e⟩
  obtain ⟨S,sub,ks,ns,all⟩ := ForceComponent.component (compact_sector D β η c)
    (requested_closed D β η c) test
  have nz (q) (hq : q ∈ S) := nonzero_defect D hn hβ (sub hq).2.1 (sub hq).2.2.1
  refine ⟨S,sub,ks,ns,fun q hq => ⟨?_,nz q hq⟩,?_⟩
  · exact free_of_sector hc (outer_ne D hb.1 hs (sub hq).1)
      (sector_ray (sub hq).2.2.1) (sub hq).2.2.2
  intro f cf
  obtain ⟨q,hq,t,e⟩ := all f (fun _ => 0) cf continuous_const
  obtain ⟨m,mp,k⟩ := forced_ray (t := t) (outer_ne D hb.1 hs (sub hq).1)
    (request_ne c (f q)) e
  exact ⟨q,hq,m,mp.lt_of_ne (fun em => nz q hq (by simpa [← em] using k)),k⟩

end SquarePeg.DefectSector
end
