import SquarePeg.PhysicalLevel
import SquarePeg.ContactPasting
import SquarePeg.ForceComponent

/-! # Connected four-contact families for the two Euclidean square errors

The tuple is ((Y,Z),(W,X)) in parameter order. The first side is YZ.
On midpoint matches the field is (|YZ|² - |XY|², 2 XY · YZ).
-/

noncomputable section
namespace SquarePeg.ContactTurn
open Set Real ChartBundle InvariantFour BalancedContinuum GapSlice
  GapContinuation CrossingMask Exchange PhysicalLevel
open scoped unitInterval

variable {γ : ℝ → ℂ} {b : I → ℝ} {z : I × Family → ℂ}

def err (a : Four) : ℂ := ⟨-dot a, -imbalance a / 2⟩

theorem continuous_err : Continuous err := by
  have c : Continuous (fun a => ((-dot a : ℝ) : ℂ) +
      ((-imbalance a / 2 : ℝ) : ℂ) * Complex.I) := by
    unfold dot imbalance firstDiag secondDiag
    fun_prop
  exact c.congr (fun a => Complex.re_add_im (err a))

theorem err_rot (a : Four) : err (rot a) = -err a := by
  apply Complex.ext <;> simp [err, dot_rot, imbalance_rot]
  ring

theorem err_ne {G : Set ℂ} (hn : ¬ HasCenteredSquare G) {a : Four}
    (ha : Genuine G a) : err a ≠ 0 := by
  intro e
  have x : -dot a = 0 := congrArg Complex.re e
  have y : -imbalance a / 2 = 0 := congrArg Complex.im e
  exact hn (square_of_joint_zero ha (by linarith) (by linarith))

theorem field (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    {w : Family → ℂ} (cw : Continuous w) (uw : ∀ x, ‖w x‖ = 1) :
    Crosses (fieldRoots γ b err w) := by
  obtain ⟨l,hl,h⟩ := compact_spacing cb hb
  refine continue_on_band D cb hl h continuous_err.continuousOn
    (fun a _ => err_rot a) ?_ cw uw
  rintro a ⟨_,hβ,ha⟩
  exact err_ne hn (genuine_root D (interior_of_band hl hβ) ha).1

def targets (γ : ℝ → ℂ) (b : I → ℝ) (z : I × Family → ℂ) :=
  {p : I × Family | p.2.2 ∈ roots γ (b p.2.1) ∧
    err p.2.2 = (‖err p.2.2‖:ℂ) * z p}

theorem compact_targets (D : ChartData γ) (cb : Continuous b)
    (cz : Continuous z) :
    IsCompact (targets γ b z) := by
  let K := (univ : Set I) ×ˢ {p : Family | p.2 ∈ roots γ (b p.1)}
  have ck : IsCompact K := isCompact_univ.prod (compact_trace D cb)
  have c : ContinuousOn (fun p : I × Family => err p.2.2) K :=
    (continuous_err.comp (continuous_snd.comp continuous_snd)).continuousOn
  have he : targets γ b z =
      {p ∈ K | err p.2.2 = (‖err p.2.2‖:ℂ) * z p} := by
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
    (lo : ∀ r q, (r,0,q) ∈ targets γ b z → s (0,q) ≤ -d)
    (hi : ∀ r q, (r,1,q) ∈ targets γ b z → d ≤ s (1,q)) :
    Crosses {p ∈ targets γ b z | s p.2 = 0} := by
  apply LevelCrossing.level (compact_targets D cb cz) cs hd
  intro f cf
  let w : Family → ℂ := fun p => z (f p,p)
  have cw : Continuous w := cz.comp (cf.prodMk continuous_id)
  obtain ⟨S,hS,_,ks,cover⟩ := field D hn cb hb cw (fun _ => uz _)
  obtain ⟨q,hq⟩ := cover 0
  obtain ⟨v,hv⟩ := cover 1
  exact ⟨S,ks,fun _ hp => hS hp,⟨(0,q),hq,lo _ _ (hS hq)⟩,
    (1,v),hv,hi _ _ (hS hv)⟩

/-- The side length is fixed throughout the connected family,
while the gap sum occupies a compact interval inside (0,1).
The direction can depend continuously on the actual tuple. -/
theorem fixed_side_half (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ,
      ∃ b : I → ℝ, Continuous b ∧ (∀ t, b t ∈ Ioo (0:ℝ) 1) ∧
      (∀ t, b t ≤ 1/2) ∧ ∀ z : I × Family → ℂ, Continuous z → (∀ p, ‖z p‖ = 1) →
        Crosses {p ∈ targets γ b z | PhysicalLevel.side p.2.2 = r} := by
  obtain ⟨δ,hd,h⟩ := side_path_half D
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,half,d,hpos,lo,hi⟩ := h r hr
  refine ⟨b,cb,hb,half,?_⟩
  intro z cz uz
  let s := fun p : Family => PhysicalLevel.side p.2 - r
  have cs : Continuous s := by unfold s PhysicalLevel.side; fun_prop
  suffices H : Crosses {p ∈ targets γ b z | s p.2 = 0} by
    simpa only [s,sub_eq_zero] using H
  exact at_level D hn cb hb cz uz cs hpos (fun _ _ hq => lo _ hq.1)
    (fun _ _ hq => hi _ hq.1)

theorem fixed_side (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ,
      ∃ b : I → ℝ, Continuous b ∧ (∀ t, b t ∈ Ioo (0:ℝ) 1) ∧
      ∀ z : I × Family → ℂ, Continuous z → (∀ p, ‖z p‖ = 1) →
        Crosses {p ∈ targets γ b z | PhysicalLevel.side p.2.2 = r} := by
  obtain ⟨δ,hd,h⟩ := fixed_side_half D hn
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,_,rest⟩ := h r hr
  exact ⟨b,cb,hb,rest⟩

/-- All marked tuples have one common cyclic order in the chart. -/
def SameOrder (G : Set ℂ) (S : Set Four) : Prop :=
  ∃ g : ℝ → ℂ, range g = G ∧ Nonempty (ChartData g) ∧ ∀ a ∈ S, TurnLabels.Ordered g a

/-- Project the crossing onto the actual ordered marks. The same lower
bound protects all six pair distances, independently of the target. -/
def Passage (G : Set ℂ) (r d : ℝ) (w : I → ℂ) (S : Set Four) : Prop :=
  IsCompact S ∧ IsConnected S ∧ SameOrder G S ∧
    (∀ a ∈ S, Genuine G a ∧ d ≤ separation a ∧ PhysicalLevel.side a = r ∧
      ∃ t : I, err a = (‖err a‖:ℂ) * w t) ∧
    (∀ t : I, ∃ a ∈ S, err a = (‖err a‖:ℂ) * w t)

theorem square_or_passage {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∀ w : I → ℂ, Continuous w → (∀ t, ‖w t‖ = 1) →
        ∃ S, Passage (range Γ) r d w S := by
  by_cases hs : HasCenteredSquare (range Γ)
  · exact Or.inl hs
  obtain ⟨g,hg,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  obtain ⟨δ,hδ,h⟩ := fixed_side D (by rwa [hg])
  refine Or.inr ⟨δ,hδ,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,go⟩ := h r hr
  obtain ⟨l,hl,hh⟩ := compact_spacing cb hb
  obtain ⟨d,hd,sep⟩ := band_separation D hl
  refine ⟨d,hd,?_⟩
  intro w cw uw
  obtain ⟨K,hK,ck,kk,cover⟩ := go (fun x => w x.1) (cw.comp continuous_fst)
    (fun x => uw x.1)
  have cp : Continuous (fun x : I × Family => x.2.2) :=
    continuous_snd.comp continuous_snd
  refine ⟨_,ck.image cp,kk.image _ cp.continuousOn,⟨g,hg,⟨D⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ordered_root D (hb p.2.1) (hK hp).1.1
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨⟨ha,e⟩,hr'⟩ := hK hp
    refine ⟨?_,sep _ ⟨_,hh p.2.1,ha⟩,hr',p.1,e⟩
    rw [← hg]
    exact (genuine_root D (hb p.2.1) ha).1
  · intro t
    obtain ⟨p,hp⟩ := cover t
    exact ⟨p.2,⟨(t,p),hp,rfl⟩,(hK hp).1.2⟩

/-- At a midpoint match these are exactly the side and diagonal errors. -/
theorem errors {G : Set ℂ} {a : Four} (ha : Genuine G a) :
    (err a).re = ‖a.1.2-a.1.1‖^2 - ‖a.1.1-a.2.2‖^2 ∧
    (err a).im - (err a).re = ‖a.2.2-a.1.2‖^2 - 2*‖a.1.2-a.1.1‖^2 ∧
    (err a).re - (err a).im = ‖a.1.1-a.2.1‖^2 - 2*‖a.1.1-a.2.2‖^2 := by
  rcases a with ⟨⟨Y,Z⟩,W,X⟩
  have h : X + Z = W + Y := ha.2.2.2.2.1
  have hw : W = X+Z-Y := by rw [h]; ring
  subst W
  simp only [err,dot,imbalance,firstDiag,secondDiag,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  constructor
  · ring
  constructor <;> ring

def raw (t : I) : ℂ := ⟨2*t-1,2*t-1-4*t*(1-t)⟩

theorem raw_ne (t : I) : raw t ≠ 0 := by
  intro e
  have hx : 2*(t:ℝ)-1 = 0 := congrArg Complex.re e
  have hy : 2*(t:ℝ)-1-4*t*(1-t) = 0 := congrArg Complex.im e
  rw [show (t:ℝ) = 1/2 by linarith] at hy
  norm_num at hy

def arc (t : I) : ℂ := raw t / (‖raw t‖:ℂ)

theorem continuous_arc : Continuous arc := by
  have c : Continuous raw := by
    have h : Continuous (fun t : I => (((raw t).re:ℂ) + ((raw t).im:ℂ) * Complex.I)) := by
      simp only [raw]
      fun_prop
    exact h.congr (fun t => Complex.re_add_im (raw t))
  exact c.div (Complex.continuous_ofReal.comp c.norm)
    (fun t => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (raw_ne t)))

theorem arc_unit (t : I) : ‖arc t‖ = 1 := by
  rw [arc,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (raw_ne t))]

theorem on_arc {a : Four} {t : I} (hn : err a ≠ 0)
    (h : err a = (‖err a‖:ℂ) * arc t) :
    ∃ k : ℝ, 0 < k ∧ (err a).re = k*(2*t-1) ∧
      (err a).im = k*(2*t-1-4*t*(1-t)) := by
  let k := ‖err a‖ / ‖raw t‖
  have e : err a = (k:ℂ) * raw t := by
    unfold k
    rw [Complex.ofReal_div,div_mul_eq_mul_div]
    simpa only [arc,← mul_div_assoc] using h
  refine ⟨k,div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr (raw_ne t)),?_,?_⟩
  · simpa [raw] using congrArg Complex.re e
  · simpa [raw] using congrArg Complex.im e

def Law (a : Four) :=
  ‖a.2.2-a.1.2‖^2 = 2*‖a.1.2-a.1.1‖^2 ∧
  ‖a.1.1-a.2.1‖^2 = 2*‖a.1.1-a.2.2‖^2

theorem law_iff {G : Set ℂ} {a : Four} (ha : Genuine G a) :
    Law a ↔ (err a).im = (err a).re := by
  obtain ⟨_,h,k⟩ := errors ha
  unfold Law
  constructor
  · rintro ⟨e,_⟩
    linarith
  · intro e
    constructor <;> linarith

/-- Both strict signs are realized on the original law. The connecting
set satisfies one weak inequality. At every equal-side point it is strict. -/
def Detour (S : Set Four) : Prop :=
  (∃ a ∈ S, Law a ∧ ‖a.1.2-a.1.1‖ < ‖a.1.1-a.2.2‖) ∧
  (∃ a ∈ S, Law a ∧ ‖a.1.1-a.2.2‖ < ‖a.1.2-a.1.1‖) ∧
  (∃ a ∈ S, ‖a.1.1-a.2.2‖ = ‖a.1.2-a.1.1‖ ∧ (err a).im < 0) ∧
  (∀ a ∈ S, (err a).im ≤ (err a).re)

theorem detour {G : Set ℂ} {r d : ℝ} {S : Set Four}
    (hn : ¬ HasCenteredSquare G) (h : Passage G r d arc S) : Detour S := by
  have at_t (t : I) : ∃ a ∈ S, Genuine G a ∧
      ∃ k : ℝ, 0 < k ∧ (err a).re = k*(2*t-1) ∧
        (err a).im = k*(2*t-1-4*t*(1-t)) := by
    obtain ⟨a,ha,e⟩ := h.2.2.2.2 t
    have g := (h.2.2.2.1 a ha).1
    exact ⟨a,ha,g,on_arc (err_ne hn g) e⟩
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,ha,g,k,hk,x,y⟩ := at_t 0
    norm_num at x y
    refine ⟨a,ha,(law_iff g).mpr (y.trans x.symm),?_⟩
    apply lt_of_not_ge
    intro hle
    linarith [(errors g).1, pow_le_pow_left₀ (norm_nonneg _) hle 2]
  · obtain ⟨a,ha,g,k,hk,x,y⟩ := at_t 1
    norm_num at x y
    refine ⟨a,ha,(law_iff g).mpr (y.trans x.symm),?_⟩
    apply lt_of_not_ge
    intro hle
    linarith [(errors g).1, pow_le_pow_left₀ (norm_nonneg _) hle 2]
  · obtain ⟨a,ha,g,k,hk,x,y⟩ := at_t ⟨1/2,by norm_num,by norm_num⟩
    norm_num at x y
    refine ⟨a,ha,?_,by linarith⟩
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [(errors g).1])
  · intro a ha
    obtain ⟨g,_,_,t,e⟩ := h.2.2.2.1 a ha
    obtain ⟨k,hk,x,y⟩ := on_arc (err_ne hn g) e
    rw [x,y]
    exact mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) t.2.1)
        (sub_nonneg.mpr t.2.2))) hk.le

/-- No regularity or degree assumptions beyond the embedding. -/
theorem square_or_detour {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S, Passage (range Γ) r d arc S ∧ Detour S := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨δ,hd,h⟩ := (square_or_passage hc hi).resolve_left hn
  refine Or.inr ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨d,hpos,go⟩ := h r hr
  obtain ⟨S,hS⟩ := go arc continuous_arc arc_unit
  exact ⟨d,hpos,S,hS,detour hn hS⟩

open RelativePhase AlignedIncidence

/-- A single connected component at fixed size carries a phase which
does not have a continuous real argument. -/
def Turns (G : Set ℂ) (r d : ℝ) (S : Set Four) : Prop :=
  IsCompact S ∧ IsConnected S ∧ SameOrder G S ∧
  (∀ a ∈ S, Genuine G a ∧ d ≤ separation a ∧ PhysicalLevel.side a = r) ∧
  Essential (∅ : Set S) (fun x => bearing (err x.val))

/-- Both forward gaps are strictly less than half a turn. -/
def Short (S : Set Four) : Prop :=
  ∃ g : ℝ → ℂ, ∃ _ : ChartData g, ∀ a ∈ S,
    ∃ β ∈ Ioo (0:ℝ) 1, β ≤ 1/2 ∧ a ∈ roots g β

theorem square_or_short_turns {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S, Turns (range Γ) r d S ∧ Short S := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨g,hg,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  obtain ⟨δ,hδ,h⟩ := fixed_side_half D (by rwa [hg])
  refine Or.inr ⟨δ,hδ,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,half,go⟩ := h r hr
  obtain ⟨l,hl,hh⟩ := compact_spacing cb hb
  obtain ⟨d,hd,sep⟩ := band_separation D hl
  let B := Prod.snd '' {p : I × Four | p.2 ∈ roots g (b p.1)}
  have sub : B ⊆ band g l := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,hh p.1,hp⟩
  let K := {a ∈ B | PhysicalLevel.side a = r}
  have ck : IsCompact K := ((compact_trace D cb).image continuous_snd).inter_right
    (isClosed_eq (show Continuous PhysicalLevel.side by unfold PhysicalLevel.side; fun_prop)
      continuous_const)
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp ck
  have gen (a : Four) (ha : a ∈ K) : Genuine (range Γ) a := by
    obtain ⟨β,hβ,hq⟩ := sub ha.1
    rw [← hg]
    exact (genuine_root D (interior_of_band hl hβ) hq).1
  have nz (x : ↥K) : err x.val ≠ 0 := err_ne hn (gen _ x.property)
  let F : ↥K → Circle := fun x => bearing (err x.val)
  have cf : Continuous F := continuous_bearing (continuous_err.comp continuous_subtype_val) nz
  have ess : Essential ∅ F := by
    rintro ⟨f,cf',he,_⟩
    obtain ⟨u,hu⟩ := ContinuousMap.exists_restrict_eq ck.isClosed
      (⟨f,cf'⟩ : ContinuousMap K ℝ)
    let z : I × Family → ℂ := fun p => -(Circle.exp (u p.2.2) : ℂ)
    have cz : Continuous z := (continuous_subtype_val.comp
      (Circle.exp.continuous.comp (u.continuous.comp
        (continuous_snd.comp continuous_snd)))).neg
    have uz (p) : ‖z p‖ = 1 := by unfold z; rw [norm_neg,Circle.norm_coe]
    obtain ⟨_,sub,_,_,sur⟩ := go z cz uz
    obtain ⟨p,hp⟩ := sur 0
    obtain ⟨⟨hm,eq⟩,sz⟩ := sub hp
    let x : ↥K := ⟨p.2,⟨p,hm,rfl⟩,sz⟩
    have ex : Circle.exp (u p.2) = bearing (err p.2) :=
      (congrArg Circle.exp (show u p.2 = f x from DFunLike.congr_fun hu x)).trans (he x)
    have rad : (‖err p.2‖:ℂ) * (bearing (err p.2) : ℂ) = err p.2 :=
      Complex.norm_mul_exp_arg_mul_I _
    change err p.2 = (‖err p.2‖:ℂ) * -(Circle.exp (u p.2) : ℂ) at eq
    rw [ex,mul_neg,rad] at eq
    exact nz x (by change err p.2 = 0; linear_combination (1/2 : ℂ) * eq)
  obtain ⟨x,hx⟩ := essential_component ess cf
  let A := connectedComponent x
  letI : CompactSpace ↥A := isCompact_iff_compactSpace.mp
    (isClosed_connectedComponent (x := x)).isCompact
  letI : ConnectedSpace ↥A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let m : ↥A → Four := fun y => y.val.val
  have cm : Continuous m := continuous_subtype_val.comp continuous_subtype_val
  refine ⟨d,hd,range m,⟨isCompact_range cm,isConnected_range cm,⟨g,hg,⟨D⟩,?_⟩,?_,
    essential_image hx m cm (fun a => bearing (err a)) (fun _ => rfl)⟩,g,D,?_⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨β,hβ,hq⟩ := sub y.val.property.1
    exact ordered_root D (interior_of_band hl hβ) hq
  · rintro _ ⟨y,rfl⟩
    exact ⟨gen _ y.val.property,sep _ (sub y.val.property.1),y.val.property.2⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨p,hp,eq⟩ := y.val.property.1
  change p.2 = m y at eq
  rw [← eq]
  exact ⟨b p.1,hb _,half _,hp⟩

theorem square_or_turns {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S, Turns (range Γ) r d S := by
  rcases square_or_short_turns hc hi with sq|⟨δ,hδ,h⟩
  · exact Or.inl sq
  refine Or.inr ⟨δ,hδ,?_⟩
  intro r hr
  obtain ⟨d,hd,S,hs,_⟩ := h r hr
  exact ⟨d,hd,S,hs⟩

end SquarePeg.ContactTurn

namespace SquarePeg.ContactTurn
open Set InvariantFour Exchange

/-- On the chosen half of the error plane the two sight lines
from W to Y and X form an acute angle. -/
theorem sight {G : Set ℂ} {a : Four} (ha : Genuine G a)
    (h : (err a).im ≤ (err a).re) :
    ‖a.1.1-a.2.2‖^2 + ‖a.1.2-a.1.1‖^2 ≤
      2 * ((a.1.1-a.2.1).re * (a.2.2-a.2.1).re +
           (a.1.1-a.2.1).im * (a.2.2-a.2.1).im) := by
  rcases a with ⟨⟨Y,Z⟩,W,X⟩
  have e : X + Z = W + Y := ha.2.2.2.2.1
  have hw : W = X+Z-Y := by rw [e]; ring
  subst W
  simp only [err,dot,imbalance,firstDiag,secondDiag,← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im] at h ⊢
  linarith

/-- This exact coordinate family realizes small errors on a polygon
with a fixed horizontal side. The polygon construction is in the note. -/
def sample (x y : ℝ) : Four :=
  ((⟨y,-1⟩,⟨y+1,-1⟩),(⟨1,x⟩,⟨0,x⟩))

theorem sample_errors (x y : ℝ) :
    BalancedContinuum.defect (sample x y) = 0 ∧
    PhysicalLevel.side (sample x y) = 1 ∧
    err (sample x y) = (⟨1-y^2-(1+x)^2,2*y⟩ : ℂ) := by
  have h : (sample x y).1.2 - (sample x y).1.1 = 1 := by
    apply Complex.ext <;> simp [sample]
  refine ⟨?_,by rw [PhysicalLevel.side,h,norm_one],?_⟩
  · apply Complex.ext <;> simp [BalancedContinuum.defect,sample]
  · apply Complex.ext <;>
      simp only [err,dot,imbalance,firstDiag,secondDiag,sample,← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.sub_re,Complex.sub_im] <;> ring

theorem sample_inverse {u v : ℝ} (hu : |u| ≤ 1/10) (hv : |v| ≤ 1/10) :
    ∃ x y : ℝ, |x| < 1/4 ∧ |y| < 1/4 ∧ err (sample x y) = (⟨u,v⟩ : ℂ) := by
  let s := 1-u-(v/2)^2
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  have lo : 9/16 < s := by
    unfold s
    nlinarith [mul_nonneg (sub_nonneg.mpr v₁) (sub_nonneg.mpr v₂)]
  have hi : s < 25/16 := by unfold s; nlinarith [sq_nonneg (v/2)]
  have hp := Real.sqrt_nonneg s
  have hs := Real.sq_sqrt ((show (0:ℝ) ≤ 9/16 by norm_num).trans lo.le)
  refine ⟨Real.sqrt s - 1,v/2,abs_lt.mpr ⟨?_,?_⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_⟩
  · have hl : (3/4:ℝ)^2 < (Real.sqrt s)^2 := by rw [hs]; convert lo using 1; norm_num
    linarith only [lt_of_pow_lt_pow_left₀ 2 hp hl]
  · have hupp : (Real.sqrt s)^2 < (5/4:ℝ)^2 := by rw [hs]; convert hi using 1; norm_num
    linarith only [lt_of_pow_lt_pow_left₀ 2 (by norm_num : (0:ℝ) ≤ 5/4) hupp]
  · rw [(sample_errors _ _).2.2]
    unfold s at *
    apply Complex.ext <;> dsimp <;> linarith

end SquarePeg.ContactTurn

namespace SquarePeg.ContactTurn
open Set Real RelativePhase AlignedIncidence Exchange InvariantFour BalancedContinuum
open scoped unitInterval

/-- A continuous requested phase factoring through an interval must
coincide with the essential phase. No selection of a path in K is needed. -/
theorem requested_phase {K : Type*} [MetricSpace K] [CompactSpace K]
    {F : K → Circle} (ne : Essential ∅ F) (cf : Continuous F)
    {W : I → Circle} (cw : Continuous W) {f : K → I} (hf : Continuous f) :
    ∃ a, F a = W (f a) := by
  let H := fun p : (ℝ × I) × K =>
    F p.2 * Circle.exp p.1.1 / W (p.1.2 * f p.2)
  have cm : Continuous (fun p : (ℝ × I) × K => p.1.2 * f p.2) :=
    (continuous_induced_rng (f := fun t : I => (t:ℝ))).2
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_subtype_val.comp (hf.comp continuous_snd)))
  have ch : Continuous H := ((cf.comp continuous_snd).mul
    (Circle.exp.continuous.comp (continuous_fst.comp continuous_fst))).div'
    (cw.comp cm)
  have np : Circle.exp π ≠ 1 := by
    intro e
    have h := congrArg (fun c : Circle => (c:ℂ)) e
    norm_num [Circle.coe_exp,Complex.exp_pi_mul_I] at h
  obtain ⟨a,ha⟩ := hit_of_homotopy (G := fun x => F x * Circle.exp π / W (f x))
    ne (fun _ h => h.elim) H ch (Complex.arg (W 0 : ℂ),0) (π,1)
    (by intro x; simp [H,Circle.exp_arg])
    (by intro x; simp [H]) (fun _ _ h => h.elim) _ np
  exact ⟨a,mul_right_cancel ((div_eq_iff_eq_mul.mp ha).trans (mul_comm _ _))⟩

/-- All requested angular passages can be found inside the same
connected family carrying the essential phase. -/
theorem inside_turns {G : Set ℂ} {r d : ℝ} {S : Set Four}
    (hn : ¬ HasCenteredSquare G) (h : Turns G r d S)
    (w : I → ℂ) (cw : Continuous w) (uw : ∀ t, ‖w t‖ = 1) :
    ∃ T ⊆ S, Passage G r d w T := by
  obtain ⟨cs,_,⟨g,hg,D,ord⟩,mem,ess⟩ := h
  letI : CompactSpace ↥S := isCompact_iff_compactSpace.mp cs
  let F := fun x : ↥S => bearing (err x.val)
  have cf : Continuous F := continuous_bearing (continuous_err.comp continuous_subtype_val)
    (fun x => err_ne hn (mem _ x.property).1)
  let W := fun t => bearing (w t)
  have cW : Continuous W := continuous_bearing cw
    (fun t => norm_ne_zero_iff.mp (by rw [uw]; exact one_ne_zero))
  let R := fun (a : Four) (t _ : I) => err a = (‖err a‖:ℂ) * w t
  let A := {a ∈ S | ∃ t, R a t 0}
  have ca : IsCompact A := by
    let B := {x ∈ S ×ˢ (univ : Set I) | R x.1 x.2 0}
    have c : Continuous (fun x : Four × I => err x.1) := continuous_err.comp continuous_fst
    have cb : IsCompact B := (cs.prod isCompact_univ).inter_right (isClosed_eq c
      ((Complex.continuous_ofReal.comp c.norm).mul (cw.comp continuous_snd)))
    have eq : Prod.fst '' B = A := by
      ext a
      constructor
      · rintro ⟨⟨p,t⟩,⟨hp,e⟩,rfl⟩
        exact ⟨hp.1,t,e⟩
      · rintro ⟨hp,t,e⟩
        exact ⟨(a,t),⟨⟨hp,mem_univ _⟩,e⟩,rfl⟩
    rw [← eq]
    exact cb.image continuous_fst
  have forced : ForceComponent.Forces A R := by
    intro f _ cf' _
    obtain ⟨x,hx⟩ := requested_phase ess cf cW (cf'.comp continuous_subtype_val)
    have rad (z : ℂ) : (‖z‖:ℂ) * (bearing z : ℂ) = z := Complex.norm_mul_exp_arg_mul_I _
    have e : err x.val = (‖err x.val‖:ℂ) * w (f x.val) := by
      change bearing (err x.val) = bearing (w (f x.val)) at hx
      have h1 := rad (err x.val)
      rw [hx] at h1
      have h2 := rad (w (f x.val))
      rw [uw,Complex.ofReal_one,one_mul] at h2
      rw [h2] at h1
      exact h1.symm
    exact ⟨x.val,⟨x.property,f x.val,e⟩,e⟩
  obtain ⟨T,sub,ct,kt,test⟩ := ForceComponent.component ca (R := R)
    (fun _ _ cf' _ => ca.isClosed.inter
      (isClosed_eq continuous_err ((Complex.continuous_ofReal.comp continuous_err.norm).mul
        (cw.comp cf')))) forced
  refine ⟨T,fun _ ha => (sub ha).1,ct,kt,⟨g,hg,D,fun _ ha => ord _ (sub ha).1⟩,?_,?_⟩
  · intro a ha
    obtain ⟨g',s',r'⟩ := mem a (sub ha).1
    exact ⟨g',s',r',(sub ha).2⟩
  · exact fun t => test (fun _ => t) (fun _ => 0) continuous_const continuous_const

/-- In one fixed connected set there are passages on both sides of the
diagonal law. The end configurations of the two passages need not agree. -/
theorem square_or_both_passages {Γ : Circle → ℂ} (hc : Continuous Γ)
    (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ d : ℝ, 0 < d ∧
      ∃ S, Turns (range Γ) r d S ∧
        (∃ A ⊆ S, Passage (range Γ) r d arc A ∧ Detour A) ∧
        (∃ B ⊆ S, Passage (range Γ) r d (fun t => -arc t) B) := by
  by_cases hn : HasCenteredSquare (range Γ)
  · exact Or.inl hn
  obtain ⟨δ,hδ,h⟩ := (square_or_turns hc hi).resolve_left hn
  refine Or.inr ⟨δ,hδ,?_⟩
  intro r hr
  obtain ⟨d,hd,S,hS⟩ := h r hr
  obtain ⟨A,hA,pa⟩ := inside_turns hn hS arc continuous_arc arc_unit
  exact ⟨d,hd,S,hS,⟨A,hA,pa,detour hn pa⟩,
    inside_turns hn hS _ continuous_arc.neg (fun t => by rw [norm_neg,arc_unit])⟩

end SquarePeg.ContactTurn
