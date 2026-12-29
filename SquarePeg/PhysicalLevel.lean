import SquarePeg.GapContinuation
import SquarePeg.LevelCrossing

/-!
# Connected direction tests at a prescribed physical size

The threshold can be any continuous function on the spacing and
the actual quadruple. At the ends of the deformation only roots
pointing in one of the tested directions need size control. This
includes physical side length with no angular restriction.
-/

noncomputable section
namespace SquarePeg.PhysicalLevel
open Set Real ChartBundle PolygonChart InvariantFour BalancedContinuum
  GapSlice GapContinuation PreferredShape CrossingMask Exchange
open scoped unitInterval

abbrev Family := I × Four

variable {γ : ℝ → ℂ} {b : I → ℝ} {z : I × Family → ℂ}

def targets (D : ChartData γ) (b : I → ℝ) (z : I × Family → ℂ) :=
  {p : I × Family | p.2.2 ∈ roots γ (b p.2.1) ∧
    preferred D p.2.2 = (‖preferred D p.2.2‖:ℂ) * z p}

theorem compact_targets (D : ChartData γ) (cb : Continuous b)
    (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) (cz : Continuous z) :
    IsCompact (targets D b z) := by
  let K := (univ : Set I) ×ˢ {p : Family | p.2 ∈ roots γ (b p.1)}
  have ck : IsCompact K := isCompact_univ.prod (compact_trace D cb)
  have c : ContinuousOn (fun p : I × Family => preferred D p.2.2) K :=
    (continuous_preferred D).comp (continuous_snd.comp continuous_snd).continuousOn
      (fun p hp => ordered_root D (hb p.2.1) hp.2)
  have he : targets D b z =
      {p ∈ K | preferred D p.2.2 = (‖preferred D p.2.2‖:ℂ) * z p} := by
    ext p
    simp only [targets,K,mem_setOf_eq,mem_prod,mem_univ,true_and]
  rw [he]
  exact ck.of_isClosed_subset (ck.isClosed.isClosed_eq c
    ((Complex.continuous_ofReal.comp_continuousOn c.norm).mul cz.continuousOn))
    (fun _ hp => hp.1)

/-- This is one connected set projecting onto all direction parameters
at size zero of the signed test s. The spacing parameter can vary. -/
theorem at_level (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (cz : Continuous z) (uz : ∀ p, ‖z p‖ = 1)
    {s : Family → ℝ} (cs : Continuous s) {d : ℝ} (hd : 0 < d)
    (lo : ∀ r q, (r,0,q) ∈ targets D b z → s (0,q) ≤ -d)
    (hi : ∀ r q, (r,1,q) ∈ targets D b z → d ≤ s (1,q)) :
    Crosses {p ∈ targets D b z | s p.2 = 0} := by
  apply LevelCrossing.level (compact_targets D cb hb cz) cs hd
  intro f cf
  let w : Family → ℂ := fun p => z (f p,p)
  have cw : Continuous w := cz.comp (cf.prodMk continuous_id)
  obtain ⟨S,hS,_,ks,cover⟩ := preferred_field D hn cb hb cw (fun _ => uz _)
  obtain ⟨q,hq⟩ := cover 0
  obtain ⟨v,hv⟩ := cover 1
  exact ⟨S,ks,fun _ hp => hS hp,⟨(0,q),hq,lo _ _ (hS hq)⟩,
    (1,v),hv,hi _ _ (hS hv)⟩

def side (q : Four) := ‖q.1.2 - q.1.1‖

theorem side_small (D : ChartData γ) {r : ℝ} (hr : 0 < r) :
    ∃ ε > (0:ℝ), ∀ β ∈ Ioo (0:ℝ) ε, ∀ q ∈ roots γ β, side q < r := by
  obtain ⟨m,hm,h⟩ := D.calibrated.small hr
  refine ⟨min m 1,lt_min hm one_pos,?_⟩
  intro β hβ q hq
  obtain ⟨a,b,d,c,u,v,w,_,rfl,e⟩ := coordinates D
    ⟨hβ.1,hβ.2.trans_le (min_le_right _ _)⟩ hq
  have ht := h (a,b) ⟨sub_pos.mpr u,
    (show b-a < m by linarith [hβ.2.trans_le (min_le_left _ _)])⟩
  change ‖γ b - γ a‖ < r
  rw [← dist_eq_norm,dist_comm]
  exact ht

theorem balanced_side_floor (D : ChartData γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ roots γ (1/2), δ ≤ side q := by
  obtain ⟨δ,hd,h⟩ := protected_scale D
  refine ⟨δ,hd,fun q hq => ?_⟩
  unfold side
  rw [norm_sub_rev]
  exact (le_min_iff.mp (le_min_iff.mp (h q hq)).1).1

/-- A spacing path with quantitative margins for a prescribed
small side. All roots at the ends satisfy the margins, regardless
of the direction that will be tested. -/
theorem side_path_half (D : ChartData γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ b : I → ℝ, Continuous b ∧
      (∀ t, b t ∈ Ioo (0:ℝ) 1) ∧ (∀ t, b t ≤ 1/2) ∧ ∃ d : ℝ, 0 < d ∧
      (∀ q ∈ roots γ (b 0), side q - r ≤ -d) ∧
      (∀ q ∈ roots γ (b 1), d ≤ side q - r) := by
  obtain ⟨δ,hd,h⟩ := balanced_side_floor D
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨ε,he,small⟩ := side_small D (half_pos hr.1)
  let a := min (ε/2) (1/4)
  have ha : 0 < a := lt_min (half_pos he) (by norm_num)
  have hae : a < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have hab : a < 1/2 := (min_le_right _ _).trans_lt (by norm_num)
  let b := fun t : I => a + (1/2-a) * t
  have cb : Continuous b := by unfold b; fun_prop
  have hb (t : I) : b t ∈ Ioo (0:ℝ) 1 := by
    unfold b
    constructor
    · exact add_pos_of_pos_of_nonneg ha (mul_nonneg (sub_nonneg.mpr hab.le) t.property.1)
    · linarith [mul_le_of_le_one_right (sub_nonneg.mpr hab.le) t.property.2]
  have b0 : b 0 = a := by simp [b]
  have b1 : b 1 = 1/2 := by simp [b]
  refine ⟨b,cb,hb,?_,_,lt_min (half_pos hr.1) (sub_pos.mpr hr.2),?_,?_⟩
  · intro t
    unfold b
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr hab.le) t.property.2]
  · intro q hq
    rw [b0] at hq
    linarith only [small a ⟨ha,hae⟩ q hq,min_le_left (r/2) (δ-r)]
  · intro q hq
    rw [b1] at hq
    linarith only [h q hq,min_le_right (r/2) (δ-r)]

theorem side_path (D : ChartData γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ b : I → ℝ, Continuous b ∧
      (∀ t, b t ∈ Ioo (0:ℝ) 1) ∧ ∃ d : ℝ, 0 < d ∧
      (∀ q ∈ roots γ (b 0), side q - r ≤ -d) ∧
      (∀ q ∈ roots γ (b 1), d ≤ side q - r) := by
  obtain ⟨δ,hd,h⟩ := side_path_half D
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,_,rest⟩ := h r hr
  exact ⟨b,cb,hb,rest⟩

/-- The side length is fixed throughout the connected family,
while the gap sum occupies a compact interval inside (0,1).
The direction can depend continuously on the actual tuple. -/
theorem constant_side (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ,
      ∃ b : I → ℝ, Continuous b ∧ (∀ t, b t ∈ Ioo (0:ℝ) 1) ∧
      ∀ z : I × Family → ℂ, Continuous z → (∀ p, ‖z p‖ = 1) →
        Crosses {p ∈ targets D b z | side p.2.2 = r} := by
  obtain ⟨δ,hd,h⟩ := side_path D
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,d,hpos,lo,hi⟩ := h r hr
  refine ⟨b,cb,hb,?_⟩
  intro z cz uz
  let s := fun p : Family => side p.2 - r
  have cs : Continuous s := by unfold s side; fun_prop
  suffices H : Crosses {p ∈ targets D b z | s p.2 = 0} by
    simpa only [s,sub_eq_zero] using H
  exact at_level D hn cb hb cz uz cs hpos (fun _ _ hq => lo _ hq.1)
    (fun _ _ hq => hi _ hq.1)

end SquarePeg.PhysicalLevel
end
