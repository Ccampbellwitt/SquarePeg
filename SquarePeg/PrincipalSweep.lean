import SquarePeg.PrincipalRays

/-!
# One connected set at prescribed physical side length

A single set contains a principal acute rhombus, a principal obtuse
rhombus and a long-side rectangle with four exact quarter turns.
The connecting parallelograms keep a common first side length and
both turn offsets vanish on the whole set.
-/

noncomputable section
namespace SquarePeg.PrincipalSweep
open Set Real Exchange ChartBundle InvariantFour CornerShape
  GapContinuation CrossingMask AlignedIncidence GapSlice
  PrincipalRays PhysicalLevel
open scoped unitInterval

variable {γ : ℝ → ℂ} {b : I → ℝ} {z : I × Family → ℂ}

def hits (D : ChartData γ) (b : I → ℝ) (z : I × Family → ℂ) :=
  {p : I × Family | p.2.2 ∈ roots γ (b p.2.1) ∧ selected D p.2.2 ∧
    corner D p.2.2 = (‖corner D p.2.2‖:ℂ) * z p}

theorem compact_hits (D : ChartData γ) (cb : Continuous b)
    (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) (cz : Continuous z) : IsCompact (hits D b z) := by
  let K := (univ : Set I) ×ˢ {p : Family | p.2 ∈ roots γ (b p.1)}
  have ck : IsCompact K := isCompact_univ.prod (compact_trace D cb)
  have ho (p : I × Family) (hp : p ∈ K) : TurnLabels.Ordered γ p.2.2 :=
    ordered_root D (hb p.2.1) hp.2
  have c : ContinuousOn (fun p : I × Family => corner D p.2.2) K :=
    (continuous_corner D).comp (continuous_snd.comp continuous_snd).continuousOn ho
  have l : ContinuousOn (fun p : I × Family => TurnLabels.labels D p.2.2) K :=
    (TurnLabels.continuous_labels D).comp (continuous_snd.comp continuous_snd).continuousOn ho
  have h := ck.isClosed.isClosed_eq c
    ((Complex.continuous_ofReal.comp_continuousOn c.norm).mul cz.continuousOn)
  have g : IsClosed {p ∈ K | TurnLabels.labels D p.2.2 = (0,0)} :=
    ck.isClosed.isClosed_eq l continuousOn_const
  have he : hits D b z =
      {p ∈ K | TurnLabels.labels D p.2.2 = (0,0)} ∩
      {p ∈ K | corner D p.2.2 = (‖corner D p.2.2‖:ℂ) * z p} := by
    ext p
    simp only [hits,selected,K,mem_setOf_eq,mem_prod,mem_univ,true_and,mem_inter_iff]
    tauto
  rw [he]
  exact ck.of_isClosed_subset (g.inter h) (fun _ hp => hp.1.1)

theorem at_size (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (cz : Continuous z) (uz : ∀ p, ‖z p‖ = 1)
    {s : Family → ℝ} (cs : Continuous s) {d : ℝ} (hd : 0 < d)
    (lo : ∀ r q, (r,0,q) ∈ hits D b z → s (0,q) ≤ -d)
    (hi : ∀ r q, (r,1,q) ∈ hits D b z → d ≤ s (1,q)) :
    Crosses {p ∈ hits D b z | s p.2 = 0} := by
  apply LevelCrossing.level (compact_hits D cb hb cz) cs hd
  intro f cf
  let w : Family → ℂ := fun p => z (f p,p)
  have cw : Continuous w := cz.comp (cf.prodMk continuous_id)
  obtain ⟨S,hS,_,ks,cover⟩ := crossing D hn cb hb cw (fun _ => uz _)
  have hs (p) (hp : p ∈ S) : (f p,p) ∈ hits D b z :=
    ⟨(hS hp).1.1,(hS hp).2,(hS hp).1.2⟩
  obtain ⟨q,hq⟩ := cover 0
  obtain ⟨v,hv⟩ := cover 1
  exact ⟨S,ks,hs,⟨(0,q),hq,lo _ _ (hs _ hq)⟩,
    (1,v),hv,hi _ _ (hs _ hv)⟩

def mid : I := ⟨1/2,by norm_num,by norm_num⟩

def sweep (a c : Four → ℝ) (p : I × Family) : ℂ :=
  -(Circle.exp (max (1-2*(p.1:ℝ)) 0 * a p.2.2 +
    max (2*(p.1:ℝ)-1) 0 * c p.2.2) : ℂ)

theorem continuous_sweep {a c : Four → ℝ} (ca : Continuous a) (cc : Continuous c) :
    Continuous (sweep a c) := by
  apply Continuous.neg
  apply Continuous.comp continuous_subtype_val
  apply Continuous.comp Circle.exp.continuous
  fun_prop

theorem sweep_norm (a c : Four → ℝ) (p : I × Family) : ‖sweep a c p‖ = 1 := by
  rw [sweep,norm_neg,Circle.norm_coe]

theorem at_left (a c : Four → ℝ) (p : Family) :
    sweep a c (0,p) = -(Circle.exp (a p.2) : ℂ) := by norm_num [sweep]

theorem at_right (a c : Four → ℝ) (p : Family) :
    sweep a c (1,p) = -(Circle.exp (c p.2) : ℂ) := by norm_num [sweep]

theorem at_mid (a c : Four → ℝ) (p : Family) :
    sweep a c (mid,p) = -1 := by norm_num [sweep,mid]

/-- The three shapes are in the same compact connected set.
The other points of the set can be general parallelograms. -/
def ContainsThree (D : ChartData γ) (r : ℝ) (S : Set Four) : Prop :=
  IsCompact S ∧ IsConnected S ∧
    (∀ q ∈ S, (∃ β ∈ Ioo (0:ℝ) 1, q ∈ roots γ β) ∧ selected D q ∧ side q = r) ∧
    (∃ q ∈ S, OrderedRhombus D 0 q) ∧
    (∃ q ∈ S, OrderedRectangle D q) ∧
    (∃ q ∈ S, OrderedRhombus D (1/2) q)

theorem samples (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    {r d : ℝ} (hd : 0 < d)
    (lo : ∀ q ∈ roots γ (b 0), side q - r ≤ -d)
    (hi : ∀ q ∈ roots γ (b 1), d ≤ side q - r) :
    ∃ S, ContainsThree D r S := by
  obtain ⟨l,hl,hb'⟩ := compact_spacing cb hb
  obtain ⟨a,ca,ea⟩ := field D (u := 0) (Or.inl rfl) hl
  obtain ⟨c,cc,ec⟩ := field D (u := 1/2) (Or.inr rfl) hl
  let z := sweep a c
  let s := fun p : Family => side p.2 - r
  have cs : Continuous s := by unfold s side; fun_prop
  obtain ⟨T,hT,ct,kt,cover⟩ := at_size D hn cb hb (continuous_sweep ca cc)
    (sweep_norm a c) cs hd (fun _ _ hq => lo _ hq.1) (fun _ _ hq => hi _ hq.1)
  let f := fun p : I × Family => p.2.2
  have cf : Continuous f := continuous_snd.comp continuous_snd
  let S := f '' T
  have points (p : I × Family) (hp : p ∈ T) :
      p.2.2 ∈ roots γ (b p.2.1) ∧ selected D p.2.2 ∧
        corner D p.2.2 = (‖corner D p.2.2‖:ℂ) * z p := (hT hp).1
  refine ⟨S,ct.image cf,kt.image _ cf.continuousOn,?_,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨⟨_,hb p.2.1,(points p hp).1⟩,(points p hp).2.1,sub_eq_zero.mp (hT hp).2⟩
  · obtain ⟨p,hp⟩ := cover 0
    obtain ⟨hq,hz,e⟩ := points (0,p) hp
    refine ⟨p.2,⟨(0,p),hp,rfl⟩,rhombus_of_ray D hn (ordered_root D (hb p.1) hq)
      hq.1 hz (Or.inl rfl) ?_⟩
    change corner D p.2 = (‖corner D p.2‖:ℂ) * sweep a c (0,p) at e
    rwa [at_left,ea _ ⟨_,hb' p.1,hq⟩] at e
  · obtain ⟨p,hp⟩ := cover mid
    obtain ⟨hq,hz,e⟩ := points (mid,p) hp
    refine ⟨p.2,⟨(mid,p),hp,rfl⟩,rectangle_of_ray D hn (ordered_root D (hb p.1) hq)
      hq.1 hz ?_⟩
    change corner D p.2 = (‖corner D p.2‖:ℂ) * sweep a c (mid,p) at e
    rwa [at_mid] at e
  · obtain ⟨p,hp⟩ := cover 1
    obtain ⟨hq,hz,e⟩ := points (1,p) hp
    refine ⟨p.2,⟨(1,p),hp,rfl⟩,rhombus_of_ray D hn (ordered_root D (hb p.1) hq)
      hq.1 hz (Or.inr rfl) ?_⟩
    change corner D p.2 = (‖corner D p.2‖:ℂ) * sweep a c (1,p) at e
    rwa [at_right,ec _ ⟨_,hb' p.1,hq⟩] at e

theorem coexisting (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ S, ContainsThree D r S := by
  obtain ⟨δ,hd,h⟩ := side_path D
  refine ⟨δ,hd,?_⟩
  intro r hr
  obtain ⟨b,cb,hb,_,hp,lo,hi⟩ := h r hr
  exact samples D hn cb hb hp lo hi

theorem square_or_three {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
    ∃ g : ℝ → ℂ, range g = range Γ ∧ ∃ D : ChartData g,
      ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ, ∃ S, ContainsThree D r S := by
  by_cases hs : HasCenteredSquare (range Γ)
  · exact Or.inl hs
  obtain ⟨g,hg,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  exact Or.inr ⟨g,hg,D,coexisting D (by rwa [hg])⟩

end SquarePeg.PrincipalSweep
end
