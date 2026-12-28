import SquarePeg.PairedDepthsRays
import SquarePeg.ArcReturnMoving

/-!
# A connected high-turn strip for a corrected residual phase

A continuous real correction on distinct ordered pairs preserves the
half-gap obstruction. The resulting target hits need only be genuine
positive residuals where the correction vanishes.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set Real RelativePhase
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O : ℂ}

private theorem strip_ends (s : Setting γ ρ O) {ε : ℝ} (ep : 0 < ε) (el : ε < π) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1/2 ∧ ∀ z,
      turn γ z O l < π ∧ 2*π-ε < turn γ z O (1-l) := by
  let θ (x : I × PairSpace) := π + x.1.val*(π-ε)
  have ct : Continuous θ := by unfold θ; fun_prop
  have rng (x : I × PairSpace) : θ x ∈ Ioo 0 (2*π) := by
    have a := sub_pos.mpr el
    exact ⟨add_pos_of_pos_of_nonneg pi_pos (mul_nonneg x.1.property.1 a.le),
      by unfold θ; linarith only [ep,mul_le_of_le_one_left a.le x.1.property.2]⟩
  obtain ⟨l,lp,lh,b⟩ := moving_ends s.cont s.positive s.bd
    (continuous_const (y := O)) ct (fun _ => s.inside) rng
  refine ⟨l,lp,lh,fun z => ⟨?_,?_⟩⟩
  · simpa only [θ,show (0:I).val = 0 from rfl,zero_mul,add_zero] using (b (0,z,z) z).1
  have e : θ (1,z,z) = 2*π-ε := by
    simp only [θ,show (1:I).val = 1 from rfl]
    ring
  exact e ▸ (b (1,z,z) z).2

/-- The correction is never evaluated at either collapsed end. -/
theorem corrected_strip (s : Setting γ ρ O) {q : PairSpace → ℝ} (cq : ContinuousOn q offDiag)
    {ε : ℝ} (ep : 0 < ε) (el : ε < π) :
    ∃ C, Strip γ O ε C ∧ ∀ p ∈ C, Hit γ ρ q (orbit p) := by
  obtain ⟨l,lp,lh,ends⟩ := strip_ends s ep el
  have rh : (1:ℝ)/2 ≤ 1-l := by linarith
  have lr := lh.trans rh
  let J := Icc l (1-l)
  haveI : ConnectedSpace J := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  let half : J := ⟨1/2,lh,rh⟩
  let A (p : J × Circle) := (p.1.val,p.2)
  have ca : Continuous A := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have gap (p : J × Circle) : (A p).1 ∈ Ioo (0:ℝ) 1 :=
    Icc_subset_Ioo lp (sub_lt_self _ lp) p.1.property
  have cp := phase_on s.cont s.inj s.sign s.bd s.miss ca gap
  let Q := fun p => q (orbit (A p))
  have cQ : Continuous Q := cq.comp_continuous (orbit_c.comp ca)
    (fun p => (rot_ne (A p).2 (gap p)).symm)
  let H := fun p => phase γ ρ (orbit (A p)) * Circle.exp (Q p)
  have ch : Continuous H := cp.mul (Circle.exp.continuous.comp cQ)
  have base : Essential ∅ (fun z => H (half,z)) := by
    rintro ⟨u,cu,eq,_⟩
    apply s.wrap
    refine ⟨fun z => u z - Q (half,z),cu.sub
      (cQ.comp (continuous_const.prodMk continuous_id)),?_,fun _ h => h.elim⟩
    intro z
    rw [Circle.exp_sub,eq]
    dsimp only [H]
    rw [mul_div_cancel_right]
    rfl
  obtain ⟨K,ck,cn,level,onto⟩ := spanning_level (a := half) isClosed_empty ch base
    (fun _ e => e.elim) (positiveRay 1) (positiveRay_ne one_pos)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp ck
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp cn
  let P := fun p : K => A p.val
  have cP : Continuous P := ca.comp continuous_subtype_val
  have off : O ∉ range γ := fun h => s.inside.ne' ((s.bd _).mpr h)
  have ct : Continuous (fun p => angle γ O (P p)) :=
    turn_c s.cont (continuous_snd.comp cP) continuous_const
      (continuous_fst.comp cP) (fun _ => off)
  obtain ⟨u,hu⟩ := onto ⟨l,le_rfl,lr⟩
  obtain ⟨v,hv⟩ := onto ⟨1-l,lr,le_rfl⟩
  obtain ⟨S,co,conn,⟨x,hx,ex⟩,⟨y,hy,ey⟩,rng⟩ :=
    Exchange.strip_crossing ct (show π < 2*π-ε by linarith) ⟨_,hu⟩ ⟨_,hv⟩
      (ends u).1.le (ends v).2.le
  refine ⟨P '' S,⟨co.image cP,conn.image P cP.continuousOn,?_,?_,
    ⟨_,⟨x,hx,rfl⟩,ex⟩,⟨_,⟨y,hy,rfl⟩,ey⟩⟩,?_⟩
  · rintro _ ⟨p,_,rfl⟩
    exact gap p.val
  · rintro _ ⟨p,hp,rfl⟩
    exact rng p hp
  rintro _ ⟨p,_,rfl⟩
  exact level p.val p.property

end SquarePeg.ArcReturn.PairedDepths.Localization
end
