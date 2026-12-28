import SquarePeg.QuadrantComponent
import SquarePeg.ContactDistance

/-! A single open component for all tilted gaps, with uniform clearance for
paths joining any of its balanced readings above a given side threshold. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Topology Filter Support RelativePhase Slanted Exchange SideIndex
open scoped unitInterval

theorem compact_bridges {Y : Type*} [TopologicalSpace Y] [LocPathConnectedSpace Y]
    {V K : Set Y} (ov : IsOpen V) (compact : IsCompact K) {x : Y}
    (sub : K ⊆ pathComponentIn x V) {m : Y → ℝ} (cm : Continuous m)
    (pos : ∀ y ∈ V, 0 < m y) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ K, JoinedIn (V ∩ {z | r < m z}) x y := by
  let R := {r : ℝ // 0 < r}
  let W := fun r : R => pathComponentIn x (V ∩ {z | r.val < m z})
  have op (r : R) : IsOpen (W r) :=
    (ov.inter (isOpen_lt continuous_const cm)).pathComponentIn _
  have full : K ⊆ ⋃ r : R, W r := by
    intro y hy
    obtain ⟨f,hf⟩ := (show JoinedIn V x y from sub hy)
    obtain ⟨a,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (cm.comp f.continuous).continuousOn
    have h := pos _ (hf a)
    exact mem_iUnion.mpr ⟨⟨m (f a)/2,half_pos h⟩,f,fun t =>
      ⟨hf t,(half_lt_self h).trans_le (lo (mem_univ t))⟩⟩
  have dir : Directed (fun a b => a ⊆ b) W := by
    intro a b
    refine ⟨⟨min a.val b.val,lt_min a.property b.property⟩,?_,?_⟩
    · exact pathComponentIn_mono fun y h => ⟨h.1,show min a.val b.val < m y from (min_le_left a.val b.val).trans_lt h.2⟩
    · exact pathComponentIn_mono fun y h => ⟨h.1,show min a.val b.val < m y from (min_le_right a.val b.val).trans_lt h.2⟩
  letI : Nonempty R := ⟨⟨1,one_pos⟩⟩
  obtain ⟨r,h⟩ := compact.elim_directed_cover W op full dir
  exact ⟨r,r.property,fun _ hy => h hy⟩

abbrev Pair := Circle × Circle
def distinct : Set Pair := {p | p.1 ≠ p.2}
theorem distinct_open : IsOpen distinct := isOpen_ne_fun continuous_fst continuous_snd

theorem pair_local : LocPathConnectedSpace Pair := by
  have op := isLocalHomeomorph_circleExp.isOpenMap
  apply (IsOpenMap.isQuotientMap (op.prodMap op)
    (Circle.exp.continuous.prodMap Circle.exp.continuous) ?_).locPathConnectedSpace
  rintro ⟨x,y⟩
  exact ⟨((x:ℂ).arg,(y:ℂ).arg),Prod.ext (Circle.exp_arg x) (Circle.exp_arg y)⟩

def direction (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : Pair) :=
  phase γ ρ p.1 p.2

def inside (γ : Circle → ℂ) (ρ : ℂ → ℝ) : Set Pair :=
  distinct ∩ direction γ ρ ⁻¹' sector

def lengthAt (γ : Circle → ℂ) (p : Pair) : ℝ := ‖γ p.2 - γ p.1‖

def margin (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : Pair) : ℝ :=
  min (lengthAt γ p) (min (ρ (first (γ p.1) (γ p.2))) (ρ (second (γ p.1) (γ p.2))))

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ}

theorem positive (d : Defining γ ρ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) {p : Pair} (hp : p ∈ inside γ ρ) :
    0 < margin γ ρ p := by
  have ne : p.1 ≠ p.2 := hp.1
  have z : direction γ ρ p ∈ sector := hp.2
  obtain ⟨a,b⟩ := angles z
  have e : phase γ ρ p.1 p.2 = Circle.exp (direction γ ρ p : ℂ).arg :=
    (Circle.exp_arg _).symm
  obtain ⟨u,v⟩ := phase_coords e
  have h := norm_pos_iff.mpr (d.nonzero miss inj ne)
  unfold margin lengthAt
  rw [u,v]
  exact lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne.symm)))
    (lt_min (mul_pos h (cos_pos_of_mem_Ioo ⟨(neg_neg_of_pos (half_pos pi_pos)).trans a,b⟩))
      (mul_pos h (sin_pos_of_pos_of_lt_pi a (b.trans (half_lt_self pi_pos)))))

def localized (γ : Circle → ℂ) (ρ : ℂ → ℝ) (x : Pair) :=
  mask (direction γ ρ) (pathComponentIn x (inside γ ρ))

def marked (γ : Circle → ℂ) (ρ : ℂ → ℝ) (x : Pair) (a b : Circle) :=
  Circle.exp π * localized γ ρ x (a,b)

theorem mark_cont (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (x : Pair) :
    ContinuousOn (fun p : Pair => marked γ ρ x p.1 p.2) distinct := by
  letI := pair_local
  exact continuousOn_const.mul (continuous_mask distinct_open (d.phase_cont cg inj miss) x)

theorem mark_essential (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ x ∈ inside γ ρ, Essential ∅ (halfTest (marked γ ρ x)) := by
  letI := pair_local
  let g := fun a : Circle => (a,a * Circle.exp π)
  have cg' : Continuous g := continuous_id.prodMk (continuous_id.mul continuous_const)
  have gd (a : Circle) : g a ∈ distinct := by
    intro e
    exact Circle.exp_pi_ne_one (mul_left_cancel (a := a)
      ((show a = a * Circle.exp π from e).symm.trans (mul_one a).symm))
  obtain ⟨x,hx,h⟩ := essential_component (F := direction γ ρ) distinct_open
    (d.phase_cont cg inj miss) cg' gd ess
  refine ⟨x,hx,(essential_iff_of_correction (l := fun _ => π) continuous_const
    (F := localized γ ρ x ∘ g) (G := halfTest (marked γ ρ x)) ?_ (by simp)).mp h⟩
  intro u
  exact (mul_div_cancel_right (Circle.exp π) (localized γ ρ x (g u))).symm

theorem marked_hit {x p : Pair} (h : marked γ ρ x p.1 p.2 = 1) :
    p ∈ pathComponentIn x (inside γ ρ) ∧ direction γ ρ p = Circle.exp (π/4) := by
  have e : localized γ ρ x p = Circle.exp π := by
    apply mul_left_cancel (a := Circle.exp π)
    rw [← Circle.exp_add,show π + π = 2 * π by ring,Circle.exp_two_pi]
    exact h
  have hmem : p ∈ pathComponentIn x (inside γ ρ) := by
    by_contra bad
    exact Circle.exp_pi_ne_one (e.symm.trans (mask_off bad))
  exact ⟨hmem,fourth_mid (pathComponentIn_subset hmem).2 ((mask_on hmem).symm.trans e)⟩

theorem on_support (d : Defining γ ρ) (sep : Separate k γ) (x : Pair)
    (p : Position) (hp : p ∈ pairs k γ) (t : ℝ) (ht : t ∈ Icc 0 (π/2)) :
    readPhase (marked γ ρ x) p ≠ Circle.exp t := by
  have off : p.2 ∉ pathComponentIn x (inside γ ρ) := by
    intro h
    have s : direction γ ρ p.2 ∈ sector := (pathComponentIn_subset h).2
    exact avoid sep d hp _ (Ioo_subset_Icc_self (angles s)) (Circle.exp_arg _).symm
  change Circle.exp π * mask _ _ p.2 ≠ _
  rw [mask_off off,mul_one]
  exact ChordAngle.apart (ht.2.trans_lt (half_lt_self pi_pos)) (by linarith [ht.1,pi_pos])

/-- Localize first. The component x is fixed before the choice of tilt. -/
theorem tilted_hit (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) {x : Pair}
    (ess : Essential ∅ (halfTest (marked γ ρ x))) (sep : Separate k γ) :
    ∃ (f : I → Position) (u v t : I), Gap k γ f u v ∧ t ∈ Ioo u v ∧
      Changes (readPhase (marked γ ρ x) ∘ f) u v ∧
      marked γ ρ x (f t).2.1 (f t).2.2 = 1 := by
  have cf := mark_cont d cg inj miss x
  have safe := on_support d sep x
  obtain ⟨f,u,v,gu,chg⟩ := sweep (F := marked γ ρ x) sep cg inj cf ess safe
  obtain ⟨t,ht,h⟩ := gu.hit (F := marked γ ρ x) cf safe chg 0 ⟨le_rfl,by positivity⟩
  exact ⟨f,u,v,t,gu,ht,chg,h.trans Circle.exp_zero⟩

theorem all_bridges (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (x : Pair) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Pair, δ ≤ lengthAt γ p → marked γ ρ x p.1 p.2 = 1 →
      JoinedIn (inside γ ρ ∩ {z | r < margin γ ρ z}) x p := by
  letI := pair_local
  let S := {p | δ ≤ lengthAt γ p}
  let K := S ∩ (fun p : Pair => marked γ ρ x p.1 p.2) ⁻¹' {1}
  have sub : S ⊆ distinct := by
    intro p hp e
    have h : 0 < lengthAt γ p := hd.trans_le hp
    simp [lengthAt,show p.1 = p.2 from e] at h
  have cs : IsClosed S := isClosed_le continuous_const (by unfold lengthAt; fun_prop)
  have ck : IsCompact K := ((mark_cont d cg inj miss x).mono sub
    |>.preimage_isClosed_of_isClosed cs isClosed_singleton).isCompact
  have cr := d.cont
  have cm : Continuous (margin γ ρ) := by unfold margin lengthAt first second; fun_prop
  obtain ⟨r,h,all⟩ := compact_bridges
    ((d.phase_cont cg inj miss).isOpen_inter_preimage distinct_open open_sector)
    ck (x := x) (fun _ hp => (marked_hit hp.2).1) cm (fun _ hp => positive d inj miss hp)
  exact ⟨r,h,fun p hp he => all _ ⟨hp,he⟩⟩

/-- Every sufficiently negative tilt has a localized jump and a balanced
inside pair connected to the same base point with a common positive margin. -/
theorem uniform_transfers (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ (x : Pair) (k₀ ε r : ℝ), x ∈ inside γ ρ ∧ k₀ < 0 ∧ 0 < ε ∧ 0 < r ∧
      ∀ k ≤ k₀, ∃ (f : I → Position) (u v t : I), Gap k γ f u v ∧ t ∈ Ioo u v ∧
        Changes (readPhase (marked γ ρ x) ∘ f) u v ∧
        (∀ s ∈ Icc u v, ε ≤ lengthAt γ (f s).2) ∧
        direction γ ρ (f t).2 = Circle.exp (π/4) ∧
        JoinedIn (inside γ ρ ∩ {z | r < margin γ ρ z}) x (f t).2 := by
  obtain ⟨x,hx,em⟩ := mark_essential d cg inj miss ess
  obtain ⟨k₀,ε,neg,ep,scale⟩ := uniform_gap_scale cg inj
  obtain ⟨r,rp,bridge⟩ := all_bridges d cg inj miss x ep
  refine ⟨x,k₀,ε,r,hx,neg,ep,rp,?_⟩
  intro k hk
  obtain ⟨sep,sc⟩ := scale k hk
  obtain ⟨f,u,v,t,g,ht,j,h⟩ := tilted_hit d cg inj miss em sep
  exact ⟨f,u,v,t,g,ht,j,sc g,(marked_hit (p := (f t).2) h).2,
    bridge _ (sc g t (Ioo_subset_Icc_self ht)) h⟩

end SquarePeg.Quadrant
