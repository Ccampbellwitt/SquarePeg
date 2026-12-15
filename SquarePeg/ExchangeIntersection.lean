import SquarePeg.AlignedIncidence

/-!
# Intersecting exchange families in a cylinder

Write an ordered chord in midpoint longitude and centered offset.
Exchange negates both coordinates. The two families can be arbitrary
compact continua. The proof uses a circle phase on their product.
-/

noncomputable section

namespace SquarePeg.Exchange

open Set RelativePhase AlignedIncidence
open scoped ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [ConnectedSpace Y]

/-- An involution on a connected space equalizes any continuous real
function at some exchanged pair. -/
theorem equalize (s : Y → Y) (hs : Continuous s) (hi : Function.Involutive s)
    {g : Y → ℝ} (hg : Continuous g) : ∃ y, g (s y) = g y := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have h : ∃ x, g (s x) ≤ g x := by
    rcases le_total (g (s y)) (g y) with h | h
    · exact ⟨y,h⟩
    · exact ⟨s y, by simpa only [hi y] using h⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨z,_,hz⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ x) (mem_univ (s x))
    (hg.comp hs).continuousOn hg.continuousOn hx (by simpa only [Function.comp_apply, hi x] using hx)
  exact ⟨z,hz⟩

/-- A map distinguishing every exchanged pair cannot have its inverse
square lifted. A lift would make the map constant after a half-angle
correction, then equalization forces a coincidence. -/
theorem inverse_square_essential (s : Y → Y) (hs : Continuous s)
    (hi : Function.Involutive s) {f : Y → Circle} (hf : Continuous f)
    (hne : ∀ y, f (s y) ≠ f y) :
    Essential ∅ (fun y => (f y)⁻¹ / f y) := by
  rintro ⟨g,hg,he,_⟩
  let w := fun y => ((Circle.exp (g y / 2) * f y : Circle) : ℂ)
  have hw : Continuous w := continuous_subtype_val.comp
    ((Circle.exp.continuous.comp (hg.div_const 2)).mul hf)
  have sq (y : Y) : w y ^ 2 = 1 := by
    unfold w
    rw [sq, ← Circle.coe_mul, mul_mul_mul_comm, ← Circle.exp_add, add_halves, he,
      ← mul_assoc, div_mul_cancel, inv_mul_cancel, Circle.coe_one]
  have hset : {y | w y = 1}ᶜ = {y | w y = -1} := by
    ext y
    change w y ≠ 1 ↔ w y = -1
    exact ⟨fun h => (sq_eq_one_iff.mp (sq y)).resolve_left h,
      fun h => by rw [h]; norm_num⟩
  have hc : IsClopen {y | w y = 1} := by
    refine ⟨isClosed_eq hw continuous_const,isClosed_compl_iff.mp ?_⟩
    rw [hset]
    exact isClosed_eq hw continuous_const
  obtain ⟨y,hy⟩ := equalize s hs hi hg
  have eq : w (s y) = w y := by
    by_cases h : {y | w y = 1}.Nonempty
    · have hh (z : Y) : w z = 1 := by
        change z ∈ {y | w y = 1}
        rw [hc.eq_univ h]
        exact mem_univ _
      rw [hh,hh]
    · have hh (z : Y) : w z = -1 := (sq_eq_one_iff.mp (sq z)).resolve_left
        (fun e => h ⟨z,e⟩)
      rw [hh,hh]
  unfold w at eq
  rw [hy] at eq
  exact hne y (mul_left_cancel (Circle.ext eq))

/-- A continuous family of circle maps on a compact connected space
cannot turn such an exchange map into its inverse. -/
theorem no_inversion [CompactSpace Y] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] (s : Y → Y) (hs : Continuous s) (hi : Function.Involutive s)
    (F : X × Y → Circle) (hf : Continuous F) (x x' : X)
    (hne : ∀ y, F (x,s y) ≠ F (x,y)) (hinv : ∀ y, F (x',y) = (F (x,y))⁻¹) : False := by
  have h0 : Continuous (fun y => F (x,y)) := hf.comp (continuous_const.prodMk continuous_id)
  have he := inverse_square_essential s hs hi h0 hne
  have hconst : Essential (∅ : Set Y) (fun _ => (1 : Circle)) := by
    apply essential_homotopy he (fun p => F p / F (x,p.2))
      (hf.div' (h0.comp continuous_snd)) x' x
    · intro y
      rw [hinv]
    · intro y
      exact div_self' _
    · intro t z h
      exact h.elim
  exact hconst ⟨fun _ => 0,continuous_const,fun _ => Circle.exp_zero,fun _ h => h.elim⟩

abbrev Cylinder := Circle × ℝ

def antipode (x : Circle) : Circle :=
  ⟨-(x : ℂ), mem_sphere_zero_iff_norm.mpr (by rw [norm_neg, Circle.norm_coe])⟩

@[simp] theorem antipode_val (x : Circle) : (antipode x : ℂ) = -(x : ℂ) := rfl

def swap (x : Cylinder) : Cylinder := (antipode x.1, -x.2)

theorem continuous_swap : Continuous swap := by
  have h : Continuous antipode := by
    apply (continuous_induced_rng (f := fun z : Circle => (z : ℂ)) (g := antipode)).2
    have hv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    exact hv.neg
  exact (h.comp continuous_fst).prodMk continuous_snd.neg

theorem swap_swap (x : Cylinder) : swap (swap x) = x := by
  exact Prod.ext (Circle.ext (neg_neg (x.1 : ℂ))) (neg_neg x.2)

def test (x y : Cylinder) : ℂ :=
  let r := (y.1 : ℂ) / (x.1 : ℂ)
  ⟨y.2 - x.2 * r.re, r.im⟩

theorem test_swap_left (x y : Cylinder) : test (swap x) y = conj (test x y) := by
  apply Complex.ext <;> simp [test,swap,div_neg]

theorem test_swap_right (x y : Cylinder) : test x (swap y) = -test x y := by
  apply Complex.ext <;> simp [test,swap,neg_div]; ring

theorem test_zero {x y : Cylinder} (h : test x y = 0) :
    y = x ∨ y = swap x := by
  let r := (y.1 : ℂ) / (x.1 : ℂ)
  have hi : r.im = 0 := congrArg Complex.im h
  have hr : y.2 - x.2 * r.re = 0 := congrArg Complex.re h
  have hn : ‖r‖ = 1 := by simp [r,norm_div]
  have he : r.re ^ 2 = 1 := by
    have hh := Complex.normSq_eq_norm_sq r
    rw [Complex.normSq_apply, hi, hn] at hh
    nlinarith
  rcases sq_eq_one_iff.mp he with h' | h'
  · have eq : r = 1 := Complex.ext h' hi
    left
    exact Prod.ext (Circle.ext (div_eq_one_iff_eq x.1.coe_ne_zero |>.mp eq))
      (by simpa [h'] using sub_eq_zero.mp hr)
  · have eq : r = -1 := Complex.ext (by simp [h']) (by simp [hi])
    right
    have hh := (div_eq_iff x.1.coe_ne_zero).mp eq
    rw [neg_one_mul] at hh
    exact Prod.ext (Circle.ext hh) (by simpa [swap,h'] using sub_eq_zero.mp hr)

private theorem radial (z : ℂ) : (‖z‖ : ℂ) * (bearing z : ℂ) = z :=
  Complex.norm_mul_exp_arg_mul_I z

private theorem bearing_conj {z : ℂ} (hz : z ≠ 0) : bearing (conj z) = (bearing z)⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))
  have h := radial (conj z)
  rw [RCLike.norm_conj] at h
  rw [h]
  simpa only [map_mul,Complex.conj_ofReal] using congrArg (starRingEnd ℂ) (radial z).symm

theorem bearing_neg_ne {z : ℂ} (hz : z ≠ 0) : bearing (-z) ≠ bearing z := by
  intro h
  have h' := radial (-z)
  rw [h,norm_neg,radial] at h'
  exact hz ((neg_eq_self ℝ ℂ).mp h'.symm)

/-- Two connected exchange-invariant families in the midpoint cylinder
intersect. Only the second needs to be compact. -/
theorem exchange_intersection {K L : Set Cylinder} (hk : IsConnected K) (hl : IsConnected L)
    (hcl : IsCompact L) (sk : ∀ x ∈ K, swap x ∈ K) (sl : ∀ y ∈ L, swap y ∈ L) :
    (K ∩ L).Nonempty := by
  by_contra dis
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp hk
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp hl
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hcl
  let s : L → L := fun y => ⟨swap y, sl y y.property⟩
  have hs : Continuous s := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Involutive s := fun y => Subtype.ext (swap_swap _)
  have n (x : K) (y : L) : test x y ≠ 0 := by
    intro h
    apply dis
    refine ⟨y.val,?_,y.property⟩
    rcases test_zero h with h'|h'
    · rw [h']
      exact x.property
    · rw [h']
      exact sk _ x.property
  let F := fun p : K × L => bearing (test p.1 p.2)
  have hF : Continuous F := by
    refine continuous_bearing (f := fun p : K × L => test p.1 p.2) ?_ (fun p => n p.1 p.2)
    have hx : Continuous (fun p : K × L => p.1.val) := continuous_subtype_val.comp continuous_fst
    have hy : Continuous (fun p : K × L => p.2.val) := continuous_subtype_val.comp continuous_snd
    have hv : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    let r := fun p : K × L => (p.2.val.1 : ℂ) / (p.1.val.1 : ℂ)
    have hh : Continuous r := (hv.comp hy.fst).div (hv.comp hx.fst)
      (fun p => p.1.val.1.coe_ne_zero)
    have mk : Continuous (fun z : ℝ × ℝ => (⟨z.1,z.2⟩ : ℂ)) := by
      have eq : (fun z : ℝ × ℝ => (⟨z.1,z.2⟩ : ℂ)) =
          fun z => (z.1 : ℂ) + (z.2 : ℂ) * Complex.I := by
        funext z
        exact (Complex.re_add_im (⟨z.1,z.2⟩ : ℂ)).symm
      rw [eq]
      exact (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact mk.comp ((hy.snd.sub (hx.snd.mul (Complex.continuous_re.comp hh))).prodMk
      (Complex.continuous_im.comp hh))
  obtain ⟨x⟩ := (inferInstance : Nonempty K)
  apply no_inversion s hs hi F hF x ⟨swap x, sk _ x.property⟩
  · intro y
    change bearing (test x (swap y)) ≠ bearing (test x y)
    rw [test_swap_right]
    exact bearing_neg_ne (n x y)
  · intro y
    change bearing (test (swap x) y) = (bearing (test x y))⁻¹
    rw [test_swap_left]
    exact bearing_conj (n x y)

end SquarePeg.Exchange
