import SquarePeg.FiniteTransfers
import SquarePeg.PhaseLocalization

/-! A compact connected set solving a continuously prescribed angle on
all slices, in the very same component used in the finite transfer theorem. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {x : Pair}

theorem requested_hit {p : Pair} {a : ℝ} (ha : a ∈ Ioo 0 (π/2))
    (h : localized γ ρ x p = Circle.exp (4*a)) :
    p ∈ pathComponentIn x (inside γ ρ) ∧ direction γ ρ p = Circle.exp a := by
  have hm : p ∈ pathComponentIn x (inside γ ρ) := by
    by_contra bad
    exact ChordAngle.apart (s := 0) (t := 4*a) (by linarith [ha.1]) (by linarith [ha.2])
      (h.symm.trans ((mask_off bad).trans Circle.exp_zero.symm))
  have s : direction γ ρ p ∈ sector := (pathComponentIn_subset hm).2
  have eq : (direction γ ρ p)^4 = Circle.exp (4*a) := (mask_on hm).symm.trans h
  rw [pow4] at eq
  obtain ⟨b,c⟩ := angles s
  refine ⟨hm,?_⟩
  rcases lt_trichotomy (4*(direction γ ρ p : ℂ).arg) (4*a) with l|l|l
  · exact False.elim (ChordAngle.apart l (by linarith [ha.2]) eq.symm)
  · exact (Circle.exp_arg _).symm.trans (congrArg Circle.exp (by linarith))
  · exact False.elim (ChordAngle.apart l (by linarith [ha.1]) eq)

theorem requested_family {T : Type*} [MetricSpace T] [CompactSpace T] [ConnectedSpace T]
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (marked γ ρ x)))
    {g : T × Circle → Pair} (c : Continuous g) (gd : ∀ p, g p ∈ distinct)
    (t₀ : T) (base : ∀ u, g (t₀,u) = (u,u * Circle.exp π))
    {a : T × Circle → ℝ} (ca : Continuous a) (ha : ∀ p, a p ∈ Ioo 0 (π/2)) :
    ∃ (K : Set (T × Circle)) (r : ℝ), IsCompact K ∧ IsConnected K ∧ 0 < r ∧
      (∀ p ∈ K, g p ∈ pathComponentIn x (inside γ ρ) ∧
        direction γ ρ (g p) = Circle.exp (a p) ∧ r ≤ margin γ ρ (g p)) ∧
      ∀ t : T, ∃ u, (t,u) ∈ K := by
  let H := fun p => marked γ ρ x (g p).1 (g p).2 / Circle.exp (4*a p)
  have ch : Continuous H := ((mark_cont d cg inj miss x).comp_continuous c gd).div'
    (Circle.exp.continuous.comp (continuous_const.mul ca))
  have he : Essential ∅ (fun u => H (t₀,u)) := by
    apply (essential_iff_of_correction (F := halfTest (marked γ ρ x))
      (l := fun u => -(4*a (t₀,u))) (by fun_prop) ?_ (by simp)).mp ess
    intro u
    unfold H halfTest
    rw [base,Circle.exp_neg]
    simp only
    rw [div_right_comm,div_self',one_div]
  obtain ⟨K,ck,conn,hits,onto⟩ := spanning_level (a := t₀) isClosed_empty ch he
    (fun _ e => e.elim) _ Circle.exp_pi_ne_one
  have data (p) (hp : p ∈ K) : g p ∈ pathComponentIn x (inside γ ρ) ∧
      direction γ ρ (g p) = Circle.exp (a p) := by
    apply requested_hit (ha p)
    exact mul_left_cancel (a := Circle.exp π) (div_eq_iff_eq_mul.mp (hits p hp))
  have cr := d.cont
  have cm : Continuous (margin γ ρ) := by unfold margin lengthAt first second; fun_prop
  obtain ⟨p,hp,lo⟩ := ck.exists_isMinOn conn.nonempty (cm.comp c).continuousOn
  exact ⟨K,_,ck,conn,positive d inj miss (pathComponentIn_subset (data p hp).1),
    fun y hy => ⟨(data y hy).1,(data y hy).2,lo hy⟩,onto⟩

/-- One compact connected set, uniformly separated, with exact balanced
readings on a prescribed closed interval of parameter gaps. -/
theorem balanced_slab (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ))
    (ess : Essential ∅ (halfTest (marked γ ρ x)))
    {l r : ℝ} (pl : 0 < l) (lp : l ≤ π) (pr : π ≤ r) (rp : r < 2*π) :
    ∃ (K : Set Pair) (b : ℝ), IsCompact K ∧ IsConnected K ∧ 0 < b ∧
      (∀ p ∈ K, p ∈ pathComponentIn x (inside γ ρ) ∧
        direction γ ρ p = Circle.exp (π/4) ∧ b ≤ margin γ ρ p ∧
        ∃ t ∈ Icc l r, p.2 = p.1 * Circle.exp t) ∧
      ∀ t ∈ Icc l r, ∃ u, (u,u * Circle.exp t) ∈ K := by
  letI : ConnectedSpace (Icc l r) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (lp.trans pr))
  let g := fun p : (Icc l r) × Circle => (p.2,p.2 * Circle.exp p.1.val)
  have c : Continuous g := continuous_snd.prodMk (continuous_snd.mul
    (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_fst)))
  have gd (p) : g p ∈ distinct := by
    intro e
    have eq := mul_left_cancel (a := p.2)
      ((show p.2 = p.2 * Circle.exp p.1.val from e).symm.trans (mul_one p.2).symm)
    exact ChordAngle.apart (pl.trans_le p.1.property.1)
      (by simpa using p.1.property.2.trans_lt rp) (eq.trans Circle.exp_zero.symm)
  obtain ⟨S,b,ck,conn,bp,data,onto⟩ := requested_family d cg inj miss ess c gd
    ⟨π,lp,pr⟩ (fun _ => rfl) (a := fun _ => π/4) continuous_const
    (fun _ => ⟨by positivity,by linarith [pi_pos]⟩)
  refine ⟨g '' S,b,ck.image c,conn.image g c.continuousOn,bp,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨(data p hp).1,(data p hp).2.1,(data p hp).2.2,p.1.val,p.1.property,rfl⟩
  intro t ht
  obtain ⟨u,hu⟩ := onto ⟨t,ht⟩
  exact ⟨u,_,hu,rfl⟩

end SquarePeg.Quadrant
