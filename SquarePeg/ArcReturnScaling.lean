import SquarePeg.ArcReturnRays

/-! A joint deformation of the two predictions must return to both zero sets.
Apply this on a single angular family to expansions and contractions. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence RelativePhase
open scoped unitInterval
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {C : Set PairSpace} {O U V : ℂ}

/-- An essential initial direction cannot be deformed to a family
missing the vertical axis without a simultaneous zero. -/
theorem PhaseSet.deform_hits (h : PhaseSet γ ρ C)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    {A B : I × ↥C → ℂ} (ca : Continuous A) (cb : Continuous B)
    (st : ∀ p : ↥C, A (0,p) = third (γ p.val.1) (γ p.val.2) ∧
      B (0,p) = fourth (γ p.val.1) (γ p.val.2))
    (stop : ∀ p : ↥C, A (1,p) ∉ range γ) :
    ∃ t : I, ∃ p : ↥C, A (t,p) ∈ range γ ∧ B (t,p) ∈ range γ := by
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp h.1
  let Z := fun x : I × ↥C => (ρ (A x) : ℂ) + (ρ (B x) : ℂ)*Complex.I
  have cz : Continuous Z := (Complex.continuous_ofReal.comp (cr.comp ca)).add
    ((Complex.continuous_ofReal.comp (cr.comp cb)).mul continuous_const)
  by_contra fail
  have nz (x : I × ↥C) : Z x ≠ 0 := by
    intro ez
    have u := congrArg Complex.re ez
    have v := congrArg Complex.im ez
    simp [Z] at u v
    exact fail ⟨x.1,x.2,(bd _).mp u,(bd _).mp v⟩
  let H := fun x => bearing (Z x)
  have ch : Continuous H := continuous_bearing cz nz
  have e : Essential (∅ : Set ↥C) (fun p => H (1,p)) := by
    refine essential_homotopy h.2.2.2 H ch 0 1 ?_ (fun _ => rfl) (fun _ _ a => a.elim)
    intro p
    simp only [H,Z,phase,residual,(st p).1,(st p).2]
  obtain ⟨p,f⟩ := RelativePhase.hit e (ch.comp (continuous_const.prodMk continuous_id))
    (fun _ d => d.elim) axis axis_ne
  have g := Exchange.radial (Z (1,p))
  change bearing (Z (1,p)) = axis at f
  rw [f,axis_coe] at g
  have u := congrArg Complex.re g.symm
  simp [Z] at u
  exact stop p ((bd _).mp u)

def rescale (O : ℂ) (k : ℝ) (Z : ℂ) := O + (k:ℂ)*(Z-O)
def ScaledHits (γ : Circle → ℂ) (O : ℂ) (p : PairSpace) (k : ℝ) :=
  rescale O k (third (γ p.1) (γ p.2)) ∈ range γ ∧
  rescale O k (fourth (γ p.1) (γ p.2)) ∈ range γ

theorem PhaseSet.scale_hits (h : PhaseSet γ ρ C) (c : Continuous γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (inj : Function.Injective γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    {s : ℝ} (stop : ∀ p ∈ C, rescale O s (third (γ p.1) (γ p.2)) ∉ range γ) :
    ∃ k, (s < k ∧ k < 1 ∨ 1 < k ∧ k < s) ∧ ∃ p ∈ C, ScaledHits γ O p k := by
  let k := fun t : I => 1 + t.val * (s - 1)
  let A := fun x : I × ↥C => rescale O (k x.1) (third (γ x.2.val.1) (γ x.2.val.2))
  let B := fun x : I × ↥C => rescale O (k x.1) (fourth (γ x.2.val.1) (γ x.2.val.2))
  have ca : Continuous A := by unfold A rescale third k; fun_prop
  have cb : Continuous B := by unfold B rescale fourth k; fun_prop
  have st (p : ↥C) : A (0,p) = third (γ p.val.1) (γ p.val.2) ∧
      B (0,p) = fourth (γ p.val.1) (γ p.val.2) := by simp [A,B,rescale,k]
  have z (p : ↥C) : A (1,p) ∉ range γ := by
    simpa [A,k] using stop p.val p.property
  obtain ⟨t,p,a,b⟩ := h.deform_hits cr bd ca cb st z
  change rescale O (k t) (third (γ p.val.1) (γ p.val.2)) ∈ range γ at a
  change rescale O (k t) (fourth (γ p.val.1) (γ p.val.2)) ∈ range γ at b
  have n : k t ≠ s := by intro e; rw [e] at a; exact stop _ p.property a
  have m : k t ≠ 1 := by
    intro e
    rw [e] at a b
    simp [rescale] at a b
    exact miss (exact_corner (mem_range_self _) (mem_range_self _)
      (inj.ne (h.2.2.1 _ p.property)).symm a b)
  refine ⟨k t,?_,p.val,p.property,a,b⟩
  rcases le_total s 1 with l|l
  · left
    refine ⟨lt_of_le_of_ne ?_ n.symm,lt_of_le_of_ne ?_ m⟩ <;>
      unfold k <;> nlinarith [t.property.1,t.property.2]
  right
  refine ⟨lt_of_le_of_ne ?_ m.symm,lt_of_le_of_ne ?_ n⟩ <;>
    unfold k <;> nlinarith [t.property.1,t.property.2]


def CommonRays (γ : Circle → ℂ) (O : ℂ) (k : ℝ) :=
  ∃ (e : ℂ) (a b : ℝ) (u v y q : Circle),
    ‖e‖ = 1 ∧ 0 < a ∧ 0 < b ∧
    γ u-O = (a:ℂ)*e ∧ γ v-O = (b:ℂ)*(diagonalTurn*e) ∧
    γ y-O = (↑(k*(√2*a+b)):ℂ)*(Complex.I*diagonalTurn*e) ∧
    γ q-O = (↑(k*(a+√2*b)):ℂ)*(-Complex.I*e)

theorem ScaledHits.rays {p : PairSpace} {k : ℝ} (h : ScaledHits γ O p k)
    (off : O ∉ range γ)
    (ang : bearing (O-γ p.2) / bearing (O-γ p.1) = Circle.exp (π+π/4)) :
    CommonRays γ O k := by
  let D := -(bearing (O-γ p.1):ℂ)
  have en : ‖D‖ = 1 := by simp [D]
  have ap (z : Circle) : 0 < ‖O-γ z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun g =>
    off ⟨z,g.symm⟩))
  have u : γ p.1-O = (↑‖O-γ p.1‖:ℂ)*D := by
    rw [show D = -(bearing (O-γ p.1):ℂ) from rfl,mul_neg,Exchange.radial,neg_sub]
  have v : γ p.2-O = (↑‖O-γ p.2‖:ℂ)*(diagonalTurn*D) := by
    have g := Exchange.radial (O-γ p.2)
    rw [(div_eq_iff_eq_mul).mp ang,Circle.coe_mul] at g
    unfold D diagonalTurn
    rw [mul_neg,mul_neg,g,neg_sub]
  obtain ⟨y,q⟩ := diagonal_corners u v
  obtain ⟨⟨x,hx⟩,⟨z,hz⟩⟩ := h
  refine ⟨D,_,_,p.1,p.2,x,z,en,ap _,ap _,u,v,?_,?_⟩
  · simp only [hx,rescale,add_sub_cancel_left,y,Complex.ofReal_mul,mul_assoc]
  rw [hz,rescale,add_sub_cancel_left,q,Complex.ofReal_mul,mul_assoc]

def AtDiagonal (γ : Circle → ℂ) (O : ℂ) (C : Set PairSpace) :=
  ∀ p ∈ C, bearing (O-γ p.2) / bearing (O-γ p.1) = Circle.exp (π+π/4)

theorem diagonal_stop (c : Continuous γ) (off : O ∉ range γ) (ang : AtDiagonal γ O C) :
    ∃ s : ℝ, 1 < s ∧ ∀ p ∈ C, rescale O s (third (γ p.1) (γ p.2)) ∉ range γ := by
  let r := fun z => ‖O-γ z‖
  have rc : Continuous r := (continuous_const.sub c).norm
  obtain ⟨x,_,lo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty rc.continuousOn
  obtain ⟨z,_,hi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty rc.continuousOn
  have ap (v : Circle) : 0 < r v := norm_pos_iff.mpr (sub_ne_zero.mpr (fun g =>
    off ⟨v,g.symm⟩))
  let s := 1 + r z / r x
  have sg : 1 < s := lt_add_of_pos_right _ (div_pos (ap z) (ap x))
  have sp : 0 < s := zero_lt_one.trans sg
  refine ⟨s,sg,?_⟩
  rintro p hp ⟨w,ew⟩
  have a : r x ≤ ‖O-third (γ p.1) (γ p.2)‖ := by
    rw [diagonal_radius (ang _ hp)]
    exact (lo (mem_univ p.2)).trans (le_add_of_nonneg_left (by positivity))
  have b : r z < s * r x := by
    rw [show s = 1 + r z / r x from rfl,add_mul,one_mul,div_mul_cancel₀ _ (ap x).ne']
    exact lt_add_of_pos_left _ (ap x)
  have g : r w = s * ‖O-third (γ p.1) (γ p.2)‖ := by
    unfold r
    rw [norm_sub_rev O (γ w),ew,rescale,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos sp,norm_sub_rev]
  have u := b.trans_le (mul_le_mul_of_nonneg_left a sp.le)
  rw [← g] at u
  exact (not_le.mpr u) (hi (mem_univ w))

/-- Both branches are obtained on the same compact essential family. -/
theorem scaled_carrier (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) :
    ∃ C, PhaseSet γ ρ C ∧ AtDiagonal γ O C ∧ AllSectors γ ρ C ∧
      (∃ k, 0 < k ∧ k < 1 ∧ ∃ p ∈ C, ScaledHits γ O p k) ∧
      (∃ k, 1 < k ∧ ∃ p ∈ C, ScaledHits γ O p k) := by
  have off : O ∉ range γ := fun e => o.ne' ((bd _).mpr e)
  obtain ⟨C,h,ang,all⟩ := angular_carrier c inj cr pos bd miss wrap o
    (show 0 < π + π/4 by positivity) (by linarith [pi_pos])
  have atD : AtDiagonal γ O C := ang
  obtain ⟨s,sg,stop⟩ := diagonal_stop c off atD
  obtain ⟨k,ks,hk⟩ := h.scale_hits c cr bd inj miss (s := 0) (O := O)
    (fun _ _ => by simpa [rescale] using off)
  obtain ⟨l,ls,hl⟩ := h.scale_hits c cr bd inj miss stop
  rcases ks with ⟨a,b⟩|⟨a,b⟩
  · rcases ls with ⟨d,e⟩|⟨d,e⟩
    · linarith
    exact ⟨C,h,ang,all,⟨k,a,b,hk⟩,⟨l,d,hl⟩⟩
  linarith

theorem common_scales (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) (wrap : Essential ∅ (test γ ρ (1/2)))
    (o : 0 < ρ O) :
    (∃ k, 0 < k ∧ k < 1 ∧ CommonRays γ O k) ∧ (∃ k, 1 < k ∧ CommonRays γ O k) := by
  have off : O ∉ range γ := fun e => o.ne' ((bd _).mpr e)
  obtain ⟨_,_,ang,_,⟨k,a,b,p,m,h⟩,⟨l,d,q,n,g⟩⟩ := scaled_carrier c inj cr pos bd miss wrap o
  exact ⟨⟨k,a,b,h.rays off (ang _ m)⟩,⟨l,d,g.rays off (ang _ n)⟩⟩

theorem scaled_swap {k : ℝ} (p : 0 < k) :
    rescale O k⁻¹ (third (rescale O k (fourth U V)) (rescale O k (third U V))) = V ∧
    rescale O k⁻¹ (fourth (rescale O k (fourth U V)) (rescale O k (third U V))) = U := by
  have n : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  simp only [rescale,third,fourth,Complex.ofReal_inv]
  constructor <;> field_simp <;> ring

theorem common_ratio {a b k : ℝ} (ap : 0 < a) (bp : 0 < b) (kp : 0 < k) :
    k*(√2*a+b) < √2*(k*(a+√2*b)) ∧ k*(a+√2*b) < √2*(k*(√2*a+b)) := by
  have d : √2^2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have e : √2*(k*(a+√2*b)) - k*(√2*a+b) = k*b := by linear_combination k*b*d
    exact sub_pos.mp (e.symm ▸ mul_pos kp bp)
  have e : √2*(k*(√2*a+b)) - k*(a+√2*b) = k*a := by linear_combination k*a*d
  exact sub_pos.mp (e.symm ▸ mul_pos kp ap)

end SquarePeg.ArcReturn
