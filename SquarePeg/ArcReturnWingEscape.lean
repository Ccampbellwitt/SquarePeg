import SquarePeg.TransportUnit
import SquarePeg.TransportAngle

/-!
A mixed argument identity and a radial obstruction to joining.
The hypotheses are the repository's actual UnitPair, including its
nonzero Reading gap. No assertion of existence of such a pair is made.
-/
noncomputable section
namespace SquarePeg.WingEscape
open Set Real SidePasting Transport Mirror AlignedIncidence Encounter
open scoped ComplexConjugate

variable {γ : ℝ → ℂ} {a : Sectors γ} {T : Set Triple}

def ang (a : Sectors γ) (Z : ℂ) (w : ℝ) : ℝ := a.ψ (γ w) Z + w

def corner (γ : ℝ → ℂ) (t : Triple) : ℂ :=
  γ t.1 + γ t.2.1 - γ t.2.2

theorem ang_exp (h : Calibrated a) {Z : ℂ} (pos : 0 < a.ρ Z) (w : ℝ) :
    Circle.exp (2*π*ang a Z w) = bearing (Z - γ w) := by
  have ne : γ w ≠ Z := fun e => pos.ne' ((a.boundary Z).mpr ⟨w,e⟩)
  rw [ang, mul_add, Circle.exp_add, a.lift _ (mem_range_self _) _ pos.le ne,
    h.param, div_mul_cancel]

theorem ang_cont (h : Calibrated a) {X : Type*} [TopologicalSpace X]
    {Z : X → ℂ} {w : X → ℝ} (c : Continuous Z) (p : Continuous w)
    (pos : ∀ t, 0 < a.ρ (Z t)) :
    Continuous fun t => ang a (Z t) (w t) := by
  exact (a.cont.comp_continuous ((h.cont.comp p).prodMk c)
    (fun t => ⟨mem_range_self _, (pos t).le,
      fun e => (pos t).ne' ((a.boundary _).mpr ⟨_,e⟩)⟩)).add p

/-- The actual predicted point moves along with both boundary parameters. -/
theorem parent_angle (h : Calibrated a) (p : Parents a T)
    {t u : Triple} (ht : t ∈ T) (hu : u ∈ T) :
    ang a (corner γ t) t.2.1 - ang a (corner γ t) t.1 =
    ang a (corner γ u) u.2.1 - ang a (corner γ u) u.1 := by
  haveI : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp p.1
  let x : T → ℝ := fun v => v.val.1
  let y : T → ℝ := fun v => v.val.2.1
  let z : T → ℝ := fun v => v.val.2.2
  let Z : T → ℂ := fun v => corner γ v.val
  have cx : Continuous x := continuous_fst.comp continuous_subtype_val
  have cy : Continuous y := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have cz : Continuous z := continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have cZ : Continuous Z := ((h.cont.comp cx).add (h.cont.comp cy)).sub (h.cont.comp cz)
  have pos (v : T) : 0 < a.ρ (Z v) := (p.2 _ v.property).2.2
  let f : T → ℝ := fun v => 2*π*ang a (Z v) (y v)
  let g : T → ℝ := fun v => 2*π*ang a (Z v) (x v) - Complex.arg Complex.I
  have cf : Continuous f := continuous_const.mul (ang_cont h cZ cy pos)
  have cg : Continuous g :=
    (continuous_const.mul (ang_cont h cZ cx pos)).sub continuous_const
  have eq (v : T) : Circle.exp (f v) = Circle.exp (g v) := by
    have e : γ (y v) - γ (z v) = Complex.I * (γ (x v) - γ (z v)) :=
      (p.2 _ v.property).2.1
    have nz : Z v - γ (y v) ≠ 0 := sub_ne_zero.mpr
      (fun k => (pos v).ne' ((a.boundary _).mpr ⟨y v,k.symm⟩))
    have rel : Z v - γ (x v) = Complex.I * (Z v - γ (y v)) := by
      change γ (x v) + γ (y v) - γ (z v) - γ (x v) =
        Complex.I * (γ (x v) + γ (y v) - γ (z v) - γ (y v))
      linear_combination e
    unfold f g
    rw [Circle.exp_sub, ang_exp h (pos v), ang_exp h (pos v), rel,
        bearing_mul Complex.I_ne_zero nz]
    change _ = bearing Complex.I * _ / bearing Complex.I
    rw [mul_div_cancel_left]
  have key := same_shift cf cg eq ⟨t,ht⟩ ⟨u,hu⟩
  apply mul_left_cancel₀ two_pi_pos.ne'
  change 2*π*ang a (corner γ t) t.2.1 -
      (2*π*ang a (corner γ t) t.1 - Complex.arg Complex.I) =
      2*π*ang a (corner γ u) u.2.1 -
      (2*π*ang a (corner γ u) u.1 - Complex.arg Complex.I) at key
  linarith

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ}

/-- Two unrotated wing increments, evaluated at different predictions. -/
theorem mixed_gap (u : UnitPair A k b s d T) :
    (ang k P A.r - ang k P b) -
      (ang k (P*A.R) s - ang k (P*A.R) A.c) = A.φ A.r - A.φ A.c := by
  have l : corner A.γ (b,A.c,d) = P := by
    change A.γ b + A.γ A.c - A.γ d = P
    rw [u.one, A.data.atC, u.origin, sub_zero]; rfl
  have r : corner A.γ (A.r,s,d) = P*A.R := by
    change A.γ A.r + A.γ s - A.γ d = P*A.R
    rw [A.data.atR, u.last_mark, u.origin, P]; ring
  have eq := parent_angle u.calibrated u.parents u.left u.right
  rw [l,r] at eq
  have m := identify A k u.interior.1.le u.interior.2.le A.r A.c
  simp only [ang] at eq ⊢
  linarith

/-- Real argument on the second wing after reflection, based at the
common endpoint R. -/
def returnAng (A : Reading) (k : Sectors A.γ) (w : ℝ) : ℝ :=
  ang k P A.r + ang k (P*A.R) A.c - ang k (P*A.R) w

theorem return_exp (u : UnitPair A k b s d T) (w : ℝ) :
    Circle.exp (2*π*returnAng A k w) = bearing (P - swap A.R (A.γ w)) := by
  have rot : Complex.I * A.R ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (norm_ne_zero_iff.mp (by rw [A.unit]; norm_num))
  have key (v : ℝ) : bearing (P - swap A.R (A.γ v)) =
      bearing (Complex.I * A.R) * (bearing (P*A.R - A.γ v))⁻¹ := by
    have ne : P*A.R - A.γ v ≠ 0 := sub_ne_zero.mpr (A.off v).2.symm
    have eq : P - swap A.R (A.γ v) = Complex.I * A.R * conj (P*A.R - A.γ v) := by
      rw [map_sub,mul_sub,← swap,← swap,swap_other A.unit]
    rw [eq,bearing_mul rot ((map_ne_zero _).mpr ne),Exchange.bearing_conj ne]
  have atc := key A.c
  rw [A.data.atC,swap_C] at atc
  rw [returnAng, mul_sub, mul_add, Circle.exp_sub, Circle.exp_add,
      ang_exp u.calibrated u.interior.1, ang_exp u.calibrated u.interior.2,
      ang_exp u.calibrated u.interior.2, key w, A.data.atC, A.data.atR, atc,
      mul_assoc, inv_mul_cancel, mul_one, div_eq_mul_inv]

def wingTurns (A : Reading) (k : Sectors A.γ) (b s : ℝ) : Set ℝ :=
  (ang k P '' Icc b A.r) ∪ (returnAng A k '' Icc A.c s)

/-- A whole interval of unwrapped directions, of length the absolute gap. -/
theorem full_interval (u : UnitPair A k b s d T) :
    uIcc (ang k P b) (ang k P b + (A.φ A.r - A.φ A.c)) ⊆ wingTurns A k b s := by
  have l : Continuous (ang k P) :=
    ang_cont u.calibrated continuous_const continuous_id (fun _ => u.interior.1)
  have r : Continuous (returnAng A k) := continuous_const.sub
    (ang_cont u.calibrated continuous_const continuous_id (fun _ => u.interior.2))
  have c : IsPreconnected (wingTurns A k b s) :=
    IsPreconnected.union (ang k P A.r)
      ⟨A.r,right_mem_Icc.mpr u.br.le,rfl⟩
      ⟨A.c,left_mem_Icc.mpr u.cs.le,by simp [returnAng]⟩
      (isPreconnected_Icc.image _ l.continuousOn)
      (isPreconnected_Icc.image _ r.continuousOn)
  have lo : ang k P b ∈ wingTurns A k b s := .inl ⟨b,left_mem_Icc.mpr u.br.le,rfl⟩
  have hi : ang k P b + (A.φ A.r - A.φ A.c) ∈ wingTurns A k b s := by
    refine .inr ⟨s,right_mem_Icc.mpr u.cs.le,?_⟩
    unfold returnAng
    linarith [mixed_gap u]
  rcases le_total (ang k P b) (ang k P b + (A.φ A.r - A.φ A.c)) with h|h
  · rw [uIcc_of_le h]; exact c.ordConnected.out lo hi
  rw [uIcc_of_ge h]; exact c.ordConnected.out hi lo

private theorem translate (a t : ℝ) {n : ℤ} (hn : n ≠ 0) :
    ∃ m : ℤ, t + m ∈ uIcc a (a + (n:ℝ)) := by
  rcases lt_or_gt_of_ne hn with h|h
  · have h' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    refine ⟨⌈a + (n:ℝ) - t⌉,mem_uIcc.mpr (.inr ⟨?_,?_⟩)⟩
    · linarith [Int.le_ceil (a + (n:ℝ) - t)]
    · linarith [Int.ceil_lt_add_one (a + (n:ℝ) - t)]
  have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  refine ⟨⌈a - t⌉,mem_uIcc.mpr (.inl ⟨?_,?_⟩)⟩
  · linarith [Int.le_ceil (a - t)]
  · linarith [Int.ceil_lt_add_one (a - t)]

def loopSet (A : Reading) (b s : ℝ) : Set ℂ :=
  A.γ '' Icc b A.r ∪ (swap A.R ∘ A.γ) '' Icc A.c s

theorem avoids (W : ℂ) (h : W ∈ loopSet A b s) : W ≠ P := by
  rcases h with ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩
  · exact (A.off t).1
  exact (swap_off A.unit (A.off t)).1

/-- Every ray out of P meets one wing or the mirror of the other. -/
theorem all_rays (u : UnitPair A k b s d T) {v : ℂ} (hv : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ P + (t:ℂ)*v ∈ loopSet A b s := by
  obtain ⟨n,hn,he⟩ := A.turn
  obtain ⟨m,hm⟩ := translate (ang k P b) (Complex.arg (-v)/(2*π)) hn
  rw [← he] at hm
  have ex : Circle.exp (2*π*(Complex.arg (-v)/(2*π) + (m:ℝ))) = bearing (-v) := by
    rw [mul_add,mul_div_cancel₀ _ two_pi_pos.ne',mul_comm (2*π) (m:ℝ),
        Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one]
    rfl
  have hit : ∃ W ∈ loopSet A b s, bearing (P-W) = bearing (-v) := by
    rcases full_interval u hm with ⟨t,ht,e⟩|⟨t,ht,e⟩
    · exact ⟨_,.inl ⟨t,ht,rfl⟩,by rw [← ang_exp u.calibrated u.interior.1,e,ex]⟩
    refine ⟨swap A.R (A.γ t),.inr ⟨t,ht,rfl⟩,?_⟩
    rw [← return_exp u,e,ex]
  obtain ⟨W,hW,hb⟩ := hit
  have ne := sub_ne_zero.mpr (avoids _ hW).symm
  have hnv : ‖-v‖ ≠ 0 := norm_ne_zero_iff.mpr (neg_ne_zero.mpr hv)
  refine ⟨‖P-W‖ / ‖-v‖, div_pos (norm_pos_iff.mpr ne) (lt_of_le_of_ne
    (norm_nonneg _) hnv.symm), ?_⟩
  have e : (↑(‖P-W‖ / ‖-v‖) : ℂ) * (-v) = P-W := by
    have e' := Exchange.radial (P-W)
    rw [hb] at e'
    rw [Complex.ofReal_div,div_mul_eq_mul_div,div_eq_iff (Complex.ofReal_ne_zero.mpr hnv)]
    calc
      _ = (‖P-W‖:ℂ) * ((‖-v‖:ℂ) * (bearing (-v):ℂ)) := by rw [Exchange.radial]
      _ = _ := by rw [mul_left_comm, e', mul_comm]
  rw [mul_neg] at e
  rwa [show P + (↑(‖P-W‖ / ‖-v‖) : ℂ) * v = W by linear_combination -e]

/-- In original coordinates one wing really goes beyond its own prediction. -/
theorem beyond_prediction (u : UnitPair A k b s d T) :
    ∃ q : ℝ, 1 < q ∧
      ((∃ x ∈ Icc b A.r, A.γ x = (q:ℂ)*P) ∨
       (∃ y ∈ Icc A.c s, A.γ y = (q:ℂ)*(P*A.R))) := by
  obtain ⟨t,ht,h⟩ := all_rays u P_ne
  refine ⟨1+t,by linarith,?_⟩
  rw [show P + (t:ℂ)*P = (↑(1+t):ℂ)*P by simp [add_mul]] at h
  rcases h with ⟨x,hx,e⟩ | ⟨y,hy,e⟩
  · exact .inl ⟨x,hx,e⟩
  right
  refine ⟨y,hy,?_⟩
  change swap A.R (A.γ y) = _ at e
  have m := congrArg (swap A.R) e
  rw [swap_twice A.unit] at m
  rw [m,← swap_P,swap,swap,map_mul,Complex.conj_ofReal,mul_left_comm]

private theorem far {q : ℝ} (hq : 1 < q) {Z : ℂ} (hZ : ‖Z‖ = √2) :
    √2 < ‖(q:ℂ)*Z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < q),hZ]
  exact lt_mul_of_one_lt_left (by positivity) hq

/-- Both wings have unit endpoints. The large contact is strictly internal. -/
theorem large_wing (u : UnitPair A k b s d T) :
    (∃ x ∈ Ioo b A.r, √2 < ‖A.γ x‖) ∨ (∃ y ∈ Ioo A.c s, √2 < ‖A.γ y‖) := by
  have hs : (1:ℝ) < √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (2:ℝ)]
  obtain ⟨q,hq,h⟩ := beyond_prediction u
  rcases h with ⟨x,hx,e⟩ | ⟨y,hy,e⟩
  · have p : √2 < ‖A.γ x‖ := by rw [e]; exact far hq P_norm
    left
    refine ⟨x,⟨lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_⟩,p⟩
    · intro he; rw [← he,u.one,norm_one] at p; exact (not_le_of_gt hs) p.le
    intro he; rw [he,A.data.atR,A.unit] at p; exact (not_le_of_gt hs) p.le
  have p : √2 < ‖A.γ y‖ := by
    rw [e]; exact far hq (by rw [norm_mul,P_norm,A.unit,mul_one])
  right
  refine ⟨y,⟨lt_of_le_of_ne hy.1 ?_,lt_of_le_of_ne hy.2 ?_⟩,p⟩
  · intro he; rw [← he,A.data.atC,Complex.norm_I] at p; exact (not_le_of_gt hs) p.le
  intro he
  rw [he,u.last_mark,norm_mul,Complex.norm_I,A.unit,one_mul] at p
  exact (not_le_of_gt hs) p.le

/-- At least one such excursion occurs as an actual acute vertex of a parent. -/
theorem large_parent (u : UnitPair A k b s d T) :
    ∃ t ∈ T, √2 < ‖A.γ t.1‖ ∨ √2 < ‖A.γ t.2.1‖ := by
  rcases large_wing u with ⟨x,hx,h⟩|⟨y,hy,h⟩
  · obtain ⟨t,ht,he⟩ := u.parents.1.intermediate_value u.left u.right
      continuous_fst.continuousOn (show x ∈ Icc b A.r from Ioo_subset_Icc_self hx)
    exact ⟨t,ht,.inl (he.symm ▸ h)⟩
  obtain ⟨t,ht,he⟩ := u.parents.1.intermediate_value u.left u.right
    (continuous_fst.comp continuous_snd).continuousOn
      (show y ∈ Icc A.c s from Ioo_subset_Icc_self hy)
  change t.2.1 = y at he
  exact ⟨t,ht,.inr (he.symm ▸ h)⟩

/-- A large excursion costs actual physical displacement at some triple. -/
theorem displacement (u : UnitPair A k b s d T) :
    ∃ t ∈ T, 2 < ‖corner A.γ t‖ + ‖A.γ t.2.2‖ := by
  obtain ⟨t,ht,hh⟩ := large_parent u
  refine ⟨t,ht,?_⟩
  have e := (u.parents.2 _ ht).2.1
  have gain {X : ℂ} (g : √2 < ‖X‖) : 2 < √2 * ‖X‖ := by
    have h := mul_lt_mul_of_pos_left g (by positivity : (0:ℝ) < √2)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rcases hh with hx|hy
  · have eq : P * A.γ t.1 = corner A.γ t + Complex.I * A.γ t.2.2 := by
      unfold corner P
      linear_combination -e
    have h := norm_add_le (corner A.γ t) (Complex.I * A.γ t.2.2)
    rw [← eq,norm_mul,P_norm,norm_mul,Complex.norm_I,one_mul] at h
    exact (gain hx).trans_le h
  have eq : conj P * A.γ t.2.1 = corner A.γ t - Complex.I * A.γ t.2.2 := by
    simp only [P,map_add,map_one,Complex.conj_I,corner]
    linear_combination -Complex.I * e - (A.γ t.1 - A.γ t.2.2) * Complex.I_mul_I
  have h := norm_sub_le (corner A.γ t) (Complex.I * A.γ t.2.2)
  rw [← eq,norm_mul,RCLike.norm_conj,P_norm,norm_mul,Complex.norm_I,one_mul] at h
  exact (gain hy).trans_le h

end SquarePeg.WingEscape
