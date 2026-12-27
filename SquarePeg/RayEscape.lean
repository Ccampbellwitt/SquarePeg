import SquarePeg.MovingDefect
import SquarePeg.CrossingMask

/-!
# From a rectangle to an exit along a prescribed midpoint direction

At fixed nonzero gap, keep equal diagonals and nonpositive scalar
product. A connected set joins an exact midpoint to one of three
exits. If the requested vector is long enough, the only possibilities
are perpendicular diagonals or consecutive vertices coinciding.
-/

noncomputable section
namespace SquarePeg.RayEscape
open Set Real ChartBundle InvariantFour BalancedContinuum BalancedCoverage
  GapSlice MovingDefect Exchange
open scoped unitInterval

/-- The mask vanishes on the entire obstacle, including points
outside the compact test set. -/
theorem mask {X : Type*} [MetricSpace X] {K A B : Set X}
    (k : IsCompact K) (ca : IsClosed A) (cb : IsClosed B)
    (avoid : ¬ ∃ S ⊆ K, IsCompact S ∧ IsConnected S ∧
      (∃ x ∈ S, x ∈ A) ∧ (∃ y ∈ S, y ∈ B)) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x ∈ K, x ∈ A → f x = 1) ∧
      (∀ x ∈ B, f x = 0) ∧ (∀ x ∈ K, f x = 0 ∨ f x = 1) ∧
      ∀ x, f x ∈ Icc (0:ℝ) 1 := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp k
  have l : IsClosed {x : K | x.val ∈ A} := ca.preimage continuous_subtype_val
  have r : IsClosed {x : K | x.val ∈ B} := cb.preimage continuous_subtype_val
  obtain ⟨V,hV,incl,dis⟩ := (OuterArc.clopen_separation_iff l r).mpr (by
    intro x hx
    refine disjoint_left.mpr ?_
    intro y hy hy'
    apply avoid
    refine ⟨Subtype.val '' connectedComponent x,?_,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨x.val,⟨x,mem_connectedComponent,rfl⟩,hx⟩,y.val,⟨y,hy,rfl⟩,hy'⟩
    rintro _ ⟨p,_,rfl⟩
    exact p.property)
  let L := B ∪ (Subtype.val '' Vᶜ)
  let R := Subtype.val '' V
  have cl : IsClosed L :=
    cb.union (hV.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have cr : IsClosed R := (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
  have lr : Disjoint L R := by
    refine disjoint_left.mpr ?_
    rintro _ u ⟨x,hx,rfl⟩
    rcases u with h|⟨y,hy,e⟩
    · exact disjoint_left.mp dis hx h
    · have he : y = x := Subtype.ext e
      subst y
      exact hy hx
  obtain ⟨f,zero,one,b⟩ := exists_continuous_zero_one_of_isClosed cl cr lr
  refine ⟨f,f.continuous,?_,fun x hx => zero (Or.inl hx),?_,b⟩
  · intro x hx ha
    exact one ⟨⟨x,hx⟩,incl ha,rfl⟩
  · intro x hx
    by_cases e : (⟨x,hx⟩ : K) ∈ V
    · exact Or.inr (one ⟨⟨x,hx⟩,e,rfl⟩)
    · exact Or.inl (zero (Or.inr ⟨⟨x,hx⟩,e,rfl⟩))

variable {γ : ℝ → ℂ} {β : ℝ} {W : Four → ℂ}

def locus (γ : ℝ → ℂ) (β : ℝ) (W : Four → ℂ) : Set Four :=
  {q ∈ slots γ β | Ray q ∧ ∃ t : I, defect q = (t:ℂ)*W q}

def Exit (W : Four → ℂ) (q : Four) : Prop :=
  ¬ Free q ∨ shape q = 0 ∨ defect q = W q

theorem compact (D : ChartData γ) (β : ℝ) (cw : Continuous W) :
    IsCompact (locus γ β W) := by
  let K := {p : I × Four | p.2 ∈ slots γ β ∩ {q | Ray q} ∧
    defect p.2 = (p.1:ℂ)*W p.2}
  have c : IsCompact K := by
    have mk := isCompact_univ (X := I) |>.prod ((compact_slots D β).inter_right ray_closed)
    have e : K = (univ ×ˢ (slots γ β ∩ {q | Ray q})) ∩
        {p : I × Four | defect p.2 = (p.1:ℂ)*W p.2} := by
      ext p
      simp only [K,mem_setOf_eq,mem_inter_iff,mem_prod,mem_univ,true_and]
    rw [e]
    exact mk.inter_right (isClosed_eq (continuous_defect.comp continuous_snd) (by fun_prop))
  have e : locus γ β W = Prod.snd '' K := by
    ext q
    constructor
    · rintro ⟨a,b,t,h⟩
      exact ⟨(t,q),⟨⟨a,b⟩,h⟩,rfl⟩
    · rintro ⟨⟨t,p⟩,⟨⟨a,b⟩,h⟩,rfl⟩
      exact ⟨a,b,t,h⟩
  rw [e]
  exact c.image continuous_snd

theorem exit_closed (cw : Continuous W) : IsClosed {q | Exit W q} :=
  free_open.isClosed_compl.union ((isClosed_eq continuous_shape continuous_const).union
    (isClosed_eq continuous_defect cw))

/-- Every field leads from an exact long rectangle to an exit
through one connected set satisfying the same two diagonal tests. -/
theorem crossing (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) (cw : Continuous W) :
    ∃ S ⊆ locus γ β W, IsCompact S ∧ IsConnected S ∧
      (∃ q ∈ S, defect q = 0) ∧ (∃ q ∈ S, Exit W q) := by
  by_contra no
  obtain ⟨f,cf,one,zero,bin,bd⟩ := mask (compact D β cw)
    (isClosed_eq continuous_defect (continuous_const (y := (0:ℂ)))) (exit_closed cw) no
  let F : I × Four → ℂ := fun x => defect x.2 - (x.1:ℂ) * ((f x.2 : ℂ) * W x.2)
  have c : Continuous F := by
    have cd := continuous_defect
    unfold F
    fun_prop
  have ok : ∀ t : I, ∀ q ∈ slots γ β, F (t,q) = 0 → Free q ∧ shape q ≠ 0 := by
    intro t q hq e
    by_contra bad
    have stop : Exit W q := by
      by_cases a : Free q
      · exact Or.inr (Or.inl (not_ne_iff.mp (fun k => bad ⟨a,k⟩)))
      · exact Or.inl a
    have eq : defect q = 0 := by simpa [F,zero q stop] using e
    have rt : q ∈ roots γ β := ⟨eq,hq⟩
    apply bad
    refine ⟨free_root D hb rt,fun hs => hn ?_⟩
    have er : imbalance q = 0 := congrArg Complex.re hs
    have ei : 2 * dot q = 0 := congrArg Complex.im hs
    exact square_of_joint_zero (genuine_root D hb rt).1 (by linarith only [ei]) er
  obtain ⟨q,hq,h,r⟩ := hit D hn hb c (by intro q; simp [F]) ok
  have eq : defect q = (f q : ℂ)*W q := sub_eq_zero.mp (by simpa [F] using h)
  have mem : q ∈ locus γ β W := ⟨hq,r,⟨f q,bd q⟩,eq⟩
  rcases bin q mem with e|e
  · have z : defect q = 0 := by simpa [e] using eq
    exact zero_ne_one (e.symm.trans (one q mem z))
  · have z : defect q = W q := by simpa [e] using eq
    exact zero_ne_one ((zero q (Or.inr (Or.inr z))).symm.trans e)

end SquarePeg.RayEscape
end
