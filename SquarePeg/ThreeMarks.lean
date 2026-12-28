import SquarePeg.ProtectedTransfers

/-! On a connected family spanning nearly a full turn, parameters missed
by both projections are confined to two short angular intervals. Apply
this to a balanced family in one fixed essential component. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange

private theorem cut_bounds (z : Circle) : -(2*π) < cut 0 z ∧ cut 0 z ≤ 0 := by
  let w := (z / Circle.exp 0 * Circle.exp π : Circle)
  change -(2*π) < (w : ℂ).arg + 0 - π ∧ (w : ℂ).arg + 0 - π ≤ 0
  constructor <;> linarith [Complex.neg_pi_lt_arg (w : ℂ), Complex.arg_le_pi (w : ℂ)]

private theorem end_cut {a u v : Circle} {δ : ℝ} (d : 0 < δ)
    (eq : v = u * Circle.exp δ) (order : cut 0 (v/a) ≤ cut 0 (u/a)) :
    cut 0 (u/a) ∈ Ioc (-δ) 0 := by
  obtain ⟨_,ub⟩ := cut_bounds (u/a)
  obtain ⟨lb,_⟩ := cut_bounds (v/a)
  refine ⟨?_,ub⟩
  by_contra! bad
  have ex : Circle.exp (cut 0 (u/a) + δ) = Circle.exp (cut 0 (v/a)) := by
    rw [Circle.exp_add,exp_cut,exp_cut,eq,div_mul_eq_mul_div]
  exact ChordAngle.apart (s := cut 0 (v/a)) (t := cut 0 (u/a) + δ)
    (by linarith) (by linarith) ex

/-- A mark missed by both projections must lie in one of two short arcs,
determined just by the two end configurations. -/
theorem two_arcs {K : Set Pair} (conn : IsPreconnected K) (sub : K ⊆ distinct)
    {δ : ℝ} (d : 0 < δ) {u v : Circle}
    (lo : (u,u * Circle.exp δ) ∈ K) (hi : (v,v * Circle.exp (2*π-δ)) ∈ K)
    {a : Circle} (miss : ∀ p ∈ K, p.1 ≠ a ∧ p.2 ≠ a) :
    cut 0 (u/a) ∈ Ioc (-δ) 0 ∨
      cut 0 ((v * Circle.exp (2*π-δ))/a) ∈ Ioc (-δ) 0 := by
  by_cases h : cut 0 ((u * Circle.exp δ)/a) ≤ cut 0 (u/a)
  · exact .inl (end_cut d rfl h)
  right
  apply end_cut (v := v) d
  · rw [mul_assoc,← Circle.exp_add,sub_add_cancel,Circle.exp_two_pi,mul_one]
  by_contra! rev
  have cf : ContinuousOn (fun p : Pair => cut 0 (p.1/a)) K :=
    cut_cont continuousOn_const (continuous_fst.continuousOn.div' continuousOn_const)
      (fun p hp => by rw [Circle.exp_zero]; exact div_ne_one.mpr (miss p hp).1)
  have cs : ContinuousOn (fun p : Pair => cut 0 (p.2/a)) K :=
    cut_cont continuousOn_const (continuous_snd.continuousOn.div' continuousOn_const)
      (fun p hp => by rw [Circle.exp_zero]; exact div_ne_one.mpr (miss p hp).2)
  obtain ⟨p,hp,e⟩ := conn.intermediate_value₂ lo hi cf cs (le_of_not_ge h) rev.le
  have eq := congrArg Circle.exp e
  rw [exp_cut,exp_cut] at eq
  rw [div_eq_mul_inv,div_eq_mul_inv] at eq
  exact sub hp (mul_right_cancel eq)

private theorem separate_marks {a b : Circle} (ne : a ≠ b) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ ≤ r, ∀ u : Circle,
      cut 0 (u/a) ∈ Ioc (-δ) 0 → cut 0 (u/b) ∈ Ioc (-δ) 0 → False := by
  have op : IsOpen {t : ℝ | Circle.exp t ≠ b/a} :=
    isOpen_ne_fun Circle.exp.continuous continuous_const
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds
    (show (0 : ℝ) ∈ {t : ℝ | Circle.exp t ≠ b/a} from
      by simp only [mem_setOf_eq,Circle.exp_zero]; exact (div_ne_one.mpr ne.symm).symm))
  refine ⟨r,rp,?_⟩
  intro δ dr u ha hb
  have close : cut 0 (u/a) - cut 0 (u/b) ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  apply sub close
  rw [Circle.exp_sub,exp_cut,exp_cut]
  rw [div_right_comm,div_div_cancel]

/-- One fixed essential component works for all triples. At least one of
the three prescribed marks occurs as an endpoint of an exactly balanced
side in this component. -/
theorem three_marks {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ x ∈ inside γ ρ, Essential ∅ (halfTest (marked γ ρ x)) ∧
      ∀ a b c : Circle, a ≠ b → a ≠ c → b ≠ c →
        ∃ p ∈ pathComponentIn x (inside γ ρ),
          direction γ ρ p = Circle.exp (π/4) ∧ 0 < margin γ ρ p ∧
          ((p.1 = a ∨ p.2 = a) ∨ (p.1 = b ∨ p.2 = b) ∨ (p.1 = c ∨ p.2 = c)) := by
  obtain ⟨x,hx,em⟩ := mark_essential d cg inj miss ess
  refine ⟨x,hx,em,?_⟩
  intro a b c ab ac bc
  obtain ⟨r,rp,ar⟩ := separate_marks ab
  obtain ⟨s,sp,as'⟩ := separate_marks ac
  obtain ⟨t,tp,at'⟩ := separate_marks bc
  let δ := min π (min r (min s t))
  have dp : 0 < δ := lt_min pi_pos (lt_min rp (lt_min sp tp))
  have ds : δ ≤ π := min_le_left _ _
  have dt : δ ≤ min r (min s t) := min_le_right _ _
  obtain ⟨K,_,_,conn,_,data,onto⟩ := balanced_slab d cg inj miss em dp ds
    (r := 2*π-δ) (by linarith) (by linarith)
  obtain ⟨u,lo⟩ := onto δ ⟨le_rfl,by linarith⟩
  obtain ⟨v,hi⟩ := onto (2*π-δ) ⟨by linarith,le_rfl⟩
  have sub : K ⊆ distinct := fun p hp => (pathComponentIn_subset (data p hp).1).1
  by_contra bad
  have avoid (z : Circle) (hz : z = a ∨ z = b ∨ z = c) (p : Pair) (hp : p ∈ K) :
      p.1 ≠ z ∧ p.2 ≠ z := by
    have all : ¬ ((p.1 = a ∨ p.2 = a) ∨ (p.1 = b ∨ p.2 = b) ∨ (p.1 = c ∨ p.2 = c)) :=
      fun h => bad ⟨p,(data p hp).1,(data p hp).2.1,
        positive d inj miss (pathComponentIn_subset (data p hp).1),h⟩
    rcases hz with rfl | rfl | rfl <;> tauto
  have alt := @two_arcs K conn.isPreconnected sub δ dp u v lo hi
  have rab := ar δ (le_min_iff.mp dt).1
  have rac := as' δ (le_min_iff.mp (le_min_iff.mp dt).2).1
  have rbc := at' δ (le_min_iff.mp (le_min_iff.mp dt).2).2
  rcases alt (avoid a (.inl rfl)) with A|A <;>
    rcases alt (avoid b (.inr (.inl rfl))) with B|B <;>
    rcases alt (avoid c (.inr (.inr rfl))) with C|C <;>
    first | exact rab _ A B | exact rac _ A C | exact rbc _ B C

end SquarePeg.Quadrant
