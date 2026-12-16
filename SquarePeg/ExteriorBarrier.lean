import SquarePeg.ExteriorZeros
import SquarePeg.ExteriorGap
import SquarePeg.HalfPlaneCrossing
import SquarePeg.PairedSweep

/-!
# One marked barrier with positive separation

A support phase jump yields one compact connected set of genuine
triples. Its missing corner lies in the exterior and blocks every
path across the supporting half-plane from the fixed anchor.
The contacts keep their marks even at the two limiting tangents.
-/

noncomputable section
namespace SquarePeg.Support
open Set Exchange RelativePhase
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool}
  {n : Circle} {Q : ℂ} {C : I → ℂ} {W : ℝ} {K : Set Mark}

structure Barrier (γ : Circle → ℂ) (ρ : ℂ → ℝ) (rev : Bool)
    (n : Circle) (Q : ℂ) (C : I → ℂ) (W : ℝ) (K : Set Mark) : Prop
    extends Frame γ ρ rev n Q C W, MarkedZeros ρ rev n Q C K where
  corners : ∀ p ∈ K, cornerB rev p.1 (C p.2) ∈ range γ ∧
    cornerM rev p.1 (C p.2) ∈ range γ
  bounds : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ K, δ ≤ ‖p.1 - C p.2‖ ∧
    ρ p.1 ≤ -δ ∧ depth n (p.1 - Q) ≤ W - δ
  blocks : ∀ g : I → ℂ, Continuous g → g 0 = Q →
    (∀ t, 0 ≤ depth n (g t - Q)) → W ≤ depth n (g 1 - Q) →
    ∃ p ∈ K, ∃ t, p.1 = g t

theorem Frame.protect (g : Frame γ ρ rev n Q C W) (d : Defining γ ρ)
    (miss : ¬ HasCenteredSquare (range γ)) (z : MarkedZeros ρ rev n Q C K)
    {p : Mark} (hp : p ∈ K) :
    0 < ‖p.1 - C p.2‖ ∧ ρ p.1 < 0 ∧ depth n (p.1 - Q) < W := by
  have ne := g.near_ne (z.out _ hp) p.2
  obtain ⟨hB,hM⟩ := (test_zero_iff _ _ _ _).mp (z.zero _ hp)
  have low := (g.strip _ hM.ge).1
  have high := (g.strip _ hB.ge).2
  rw [corner_depth] at low
  refine ⟨norm_pos_iff.mpr (sub_ne_zero.mpr ne),?_,by linarith [g.width p.2]⟩
  rcases lt_trichotomy (ρ p.1) 0 with h|h|h
  · exact h
  · exact (d.test_ne miss rev ((d.zero _).mp h) (g.mark p.2) ne (z.zero _ hp)).elim
  · exact (not_le.mpr (g.strict_strip d h).2 (z.out p hp)).elim

theorem Frame.barrier (g : Frame γ ρ rev n Q C W) (d : Defining γ ρ)
    (miss : ¬ HasCenteredSquare (range γ)) : ∃ K, Barrier γ ρ rev n Q C W K := by
  obtain ⟨K,z⟩ := g.marked_zeros d miss
  refine ⟨K,g,z,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hB,hM⟩ := (test_zero_iff _ _ _ _).mp (z.zero _ hp)
    exact ⟨(d.zero _).mp hB,(d.zero _).mp hM⟩
  · let a := fun p : Mark => min ‖p.1 - C p.2‖
      (min (-ρ p.1) (W - depth n (p.1 - Q)))
    have cc := g.cont
    have cr := d.cont
    have ca : Continuous a := by unfold a depth; fun_prop
    obtain ⟨q,hq,lo⟩ := z.compact.exists_isMinOn z.conn.nonempty ca.continuousOn
    obtain ⟨h,e,b⟩ := g.protect d miss z hq
    refine ⟨a q,lt_min h (lt_min (neg_pos.mpr e) (sub_pos.mpr b)),?_⟩
    intro p hp
    have least : a q ≤ a p := lo hp
    simp only [a,le_min_iff] at least
    exact ⟨least.1,by unfold a; linarith [least.2.1],by unfold a; linarith [least.2.2]⟩
  · intro path cp first out finish
    letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp z.conn
    obtain ⟨a,ha,ar,ai⟩ := z.high
    obtain ⟨b,hb,br,bi⟩ := z.low
    let P : K → ℂ := fun p => outward n Q p.val.1
    have cP : Continuous P := (outward_cont n Q).comp continuous_subtype_val.fst
    have pr (x : K) : 0 ≤ (P x).re := z.out _ x.property
    have fin (x : K) : (P x).re < (outward n Q (path 1)).re :=
      (g.protect d miss z x.property).2.2.trans_le finish
    obtain ⟨p,t,e⟩ := HalfPlaneCrossing.crossing cP pr
      (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) ar ai br bi ((outward_cont n Q).comp cp)
      out (by simp [outward,first]) fin
    exact ⟨p.val,p.property,t,sub_left_inj.mp ((div_left_inj' n.coe_ne_zero).mp e)⟩

/-- No hypothesis about extrema, zeros of the exterior test,
or components of a triangle space is needed. -/
theorem Defining.exterior_barrier (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ) (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ rev n Q C W K, Barrier γ ρ rev n Q C W K := by
  obtain ⟨_,_,_,g,chg,_⟩ := d.support_contacts hγ inj miss ess
  obtain ⟨rev,n,Q,C,W,s⟩ := g.frame hγ inj d chg
  exact ⟨rev,n,Q,C,W,s.barrier d miss⟩

end SquarePeg.Support
