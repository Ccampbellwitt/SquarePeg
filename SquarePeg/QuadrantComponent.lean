import SquarePeg.GapTransfer
import Mathlib.Topology.Connected.LocPathConnected

/-! Localizing an essential circle phase to one path component of its open first quadrant. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Topology Filter Support RelativePhase

def sector : Set Circle := {z | 0 < (z : ℂ).re ∧ 0 < (z : ℂ).im}

theorem open_sector : IsOpen sector := by
  have c : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  exact (isOpen_lt continuous_const (Complex.continuous_re.comp c)).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp c))

theorem mid_mem : Circle.exp (π/4) ∈ sector := by
  simp only [sector,mem_setOf_eq,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,cos_pi_div_four,sin_pi_div_four]
  constructor <;> positivity

theorem angles {z : Circle} (h : z ∈ sector) : (z : ℂ).arg ∈ Ioo 0 (π/2) := by
  refine ⟨(Complex.arg_nonneg_iff.mpr h.2.le).lt_of_ne ?_,
    Complex.arg_lt_pi_div_two_iff.mpr (.inl h.1)⟩
  intro e
  exact h.2.ne (Complex.arg_eq_zero_iff.mp e.symm).2.symm

theorem pow4 (z : Circle) : z ^ 4 = Circle.exp (4 * (z : ℂ).arg) := by
  rw [show 4 * (z : ℂ).arg = ((z : ℂ).arg + (z : ℂ).arg) +
    ((z : ℂ).arg + (z : ℂ).arg) by ring]
  simp only [Circle.exp_add,Circle.exp_arg,pow_succ,pow_zero,one_mul,mul_assoc]

theorem fourth_mid {z : Circle} (h : z ∈ sector) (e : z ^ 4 = Circle.exp π) :
    z = Circle.exp (π/4) := by
  rw [pow4] at e
  obtain ⟨a,b⟩ := angles h
  rcases lt_trichotomy (4*(z : ℂ).arg) π with l|l|l
  · exact False.elim (ChordAngle.apart l (by linarith [pi_pos]) e.symm)
  · exact (Circle.exp_arg z).symm.trans (congrArg Circle.exp (by linarith))
  · exact False.elim (ChordAngle.apart l (by linarith [pi_pos]) e)

private theorem quotient_misses {z : Circle} (h : z ∈ sector) :
    z / z ^ 4 ≠ Circle.exp (π/4) := by
  obtain ⟨a,b⟩ := angles h
  have eq : Circle.exp ((z:ℂ).arg - 4 * (z:ℂ).arg) = z / z ^ 4 := by
    rw [Circle.exp_sub,Circle.exp_arg,← pow4]
  rw [← eq]
  exact (ChordAngle.apart (by linarith [pi_pos]) (by linarith [pi_pos])).symm

variable {Y : Type*}
  {D : Set Y} {F : Y → Circle}

def mask (F : Y → Circle) (U : Set Y) (x : Y) : Circle := by
  classical
  exact if x ∈ U then F x ^ 4 else 1

theorem mask_on {x : Y} {U : Set Y} (h : x ∈ U) : mask F U x = F x ^ 4 :=
  if_pos h

theorem mask_off {x : Y} {U : Set Y} (h : x ∉ U) : mask F U x = 1 :=
  if_neg h

variable [TopologicalSpace Y] [LocPathConnectedSpace Y]

theorem frontier_out {V : Set Y} (op : IsOpen V) (x : Y) {y : Y}
    (h : y ∈ frontier (pathComponentIn x V)) : y ∉ V := by
  intro hy
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp h.1 (pathComponentIn y V)
    (op.pathComponentIn y) (mem_pathComponentIn_self hy)
  have e := (pathComponentIn_congr hz).symm.trans (pathComponentIn_congr hz')
  exact h.2 (by rw [(op.pathComponentIn x).interior_eq, ← e]; exact mem_pathComponentIn_self hy)

theorem continuous_mask (od : IsOpen D) (cf : ContinuousOn F D) (x : Y) :
    ContinuousOn (mask F (pathComponentIn x (D ∩ F ⁻¹' sector))) D := by
  classical
  let V := D ∩ F ⁻¹' sector
  have ov : IsOpen V := cf.isOpen_inter_preimage od open_sector
  apply ContinuousOn.if _ ((cf.pow 4).mono inter_subset_left) continuousOn_const
  rintro y ⟨hy,h⟩
  have out : F y ∉ sector := fun a => frontier_out ov x h ⟨hy,a⟩
  have cont := cf.continuousAt (od.mem_nhds hy)
  have co : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  have lim := co.continuousAt.comp cont
  have fr : ∃ᶠ u in 𝓝 y, F u ∈ sector :=
    (mem_closure_iff_frequently.mp h.1).mono fun _ hu => (pathComponentIn_subset hu).2
  have real : 0 ≤ (F y : ℂ).re := isClosed_Ici.mem_of_frequently_of_tendsto
    (fr.mono fun _ hu => hu.1.le) (Complex.continuous_re.continuousAt.comp lim)
  have imag : 0 ≤ (F y : ℂ).im := isClosed_Ici.mem_of_frequently_of_tendsto
    (fr.mono fun _ hu => hu.2.le) (Complex.continuous_im.continuousAt.comp lim)
  change F y ^ 4 = 1
  rw [pow4]
  rcases imag.eq_or_lt with e|e
  · rw [Complex.arg_eq_zero_iff.mpr ⟨real,e.symm⟩,mul_zero,Circle.exp_zero]
  have re := real.eq_or_lt.resolve_right fun a => out ⟨a,e⟩
  rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨re.symm,e⟩,show 4*(π/2) = 2*π by ring,
    Circle.exp_two_pi]

private theorem lift_product {X ι : Type*} [TopologicalSpace X]
    (f : ι → X → Circle) (s : Finset ι) (h : ∀ i, ¬ Essential ∅ (f i)) :
    ∃ l : X → ℝ, Continuous l ∧ ∀ x, Circle.exp (l x) = ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,continuous_const,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a,ca,ea⟩ := ih
    obtain ⟨b,cb,eb,_⟩ := not_not.mp (h i)
    exact ⟨fun x => b x + a x,cb.add ca,fun x => by
      rw [Circle.exp_add,eb,ea,Finset.prod_insert hi]⟩

/-- One component carries a nonliftable phase on the prescribed compact test.
The test is not required to be injective. -/
theorem essential_component {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (od : IsOpen D) (cf : ContinuousOn F D) {g : X → Y} (cg : Continuous g)
    (gd : ∀ x, g x ∈ D) (ess : Essential ∅ (F ∘ g)) :
    ∃ x ∈ D ∩ F ⁻¹' sector, Essential ∅ (mask F (pathComponentIn x (D ∩ F ⁻¹' sector)) ∘ g) := by
  classical
  let V := D ∩ F ⁻¹' sector
  let C := {U : Set Y // ∃ x ∈ V, U = pathComponentIn x V}
  have ov : IsOpen V := cf.isOpen_inter_preimage od open_sector
  have op (i : C) : IsOpen i.val := by
    obtain ⟨x,_,e⟩ := i.property
    rw [e]; exact ov.pathComponentIn _
  have sub (i : C) : i.val ⊆ V := by
    obtain ⟨x,_,e⟩ := i.property
    rw [e]; exact pathComponentIn_subset
  have unique (i j : C) {y : Y} (a : y ∈ i.val) (b : y ∈ j.val) : i = j := by
    obtain ⟨x,_,ex⟩ := i.property
    obtain ⟨z,_,ez⟩ := j.property
    rw [ex] at a; rw [ez] at b
    exact Subtype.ext (ex.trans ((pathComponentIn_congr a).symm.trans
      ((pathComponentIn_congr b).trans ez.symm)))
  have cf' : Continuous (F ∘ g) := cf.comp_continuous cg gd
  have compact : IsCompact {u | F (g u) = Circle.exp (π/4)} :=
    (isClosed_eq cf' continuous_const).isCompact
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover (fun i : C => g ⁻¹' i.val)
    (fun i => (op i).preimage cg) (by
      intro u hu
      have hy : g u ∈ V := ⟨gd u,show F (g u) ∈ sector by rw [show F (g u) = _ from hu]; exact mid_mem⟩
      exact mem_iUnion.mpr ⟨⟨pathComponentIn (g u) V,_,hy,rfl⟩,mem_pathComponentIn_self hy⟩)
  by_contra! bad
  let f := fun i : C => mask F i.val ∘ g
  obtain ⟨l,cl,el⟩ := lift_product f s (by
    intro i
    obtain ⟨x,hx,e⟩ := i.property
    unfold f; rw [e]; exact bad x hx)
  let R := fun u => F (g u) / Circle.exp (l u)
  have cr : Continuous R := cf'.div' (Circle.exp.continuous.comp cl)
  have avoid (u : X) (_ : u ∈ univ) : R u ≠ Circle.exp (π/4) := by
    unfold R
    rw [el]
    by_cases yes : ∃ i ∈ s, g u ∈ i.val
    · obtain ⟨i,hi,hu⟩ := yes
      rw [Finset.prod_eq_single_of_mem i hi (fun j _ ne =>
        show f j u = 1 from mask_off (fun hj => ne (unique j i hj hu)))]
      change F (g u) / mask F i.val (g u) ≠ _
      rw [mask_on hu]
      exact quotient_misses (sub i hu).2
    · rw [Finset.prod_eq_one (fun i hi => show f i u = 1 from
        mask_off (fun hu => yes ⟨i,hi,hu⟩)),div_one]
      intro e
      obtain ⟨i,hi⟩ := mem_iUnion.mp (cover e)
      obtain ⟨hs,hu⟩ := mem_iUnion.mp hi
      exact yes ⟨i,hs,hu⟩
  have c : Continuous (fun u => cut (π/4) (R u)) := by
    exact continuous_iff_continuousAt.mpr (fun _ =>
      (cut_cont continuousOn_const cr.continuousOn avoid).continuousAt univ_mem)
  refine ess ⟨fun u => cut (π/4) (R u) + l u,c.add cl,?_,by simp⟩
  intro u
  rw [Circle.exp_add,exp_cut]
  exact div_mul_cancel _ _

end SquarePeg.Quadrant
