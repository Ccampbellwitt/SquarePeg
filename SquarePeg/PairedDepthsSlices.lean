import SquarePeg.PairedDepthsFamily

/-! Fix one share without losing connectedness. The two limiting
parameters and the half share have different geometric meanings. -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set ForceComponent
open scoped unitInterval

def halfShare : I := ⟨1/2, by norm_num, by norm_num⟩

variable {f g : ℝ → ℝ} {L s t h : ℝ} {θ η : I}

theorem split_changes (v : Genuine f g L s t h) (e : AtShares f g s t h θ η) :
    leftChange f s t h = (θ : ℝ)*(leftChange f s t h + rightChange g s t h) ∧
    rightChange g s t h = (1-(θ : ℝ))*(leftChange f s t h + rightChange g s t h) ∧
    -(leftChange f s t h + rightChange g s t h) =
      (η : ℝ)*(h-(f s+g t)-(leftChange f s t h + rightChange g s t h)) :=
  shares_eq (sub_nonneg.mpr v.outer) e

theorem profile_share (v : Genuine f g L s t h) (e : AtShares f g s t h θ 0) :
    leftChange f s t h = 0 ∧ rightChange g s t h = 0 ∧ f s + g t < h := by
  have z := (split_changes v e).2.2
  rw [Set.Icc.coe_zero,zero_mul] at z
  exact ⟨by linarith [v.left,v.right],by linarith [v.left,v.right],by linarith [v.gap]⟩

theorem inner_share (v : Genuine f g L s t h) (e : AtShares f g s t h θ halfShare) :
    f (s-h) + g (t-h) = h ∧ f s + g t < h ∧
    leftChange f s t h + rightChange g s t h < 0 := by
  have z := (split_changes v e).2.2
  rw [show (halfShare : ℝ) = 1/2 from rfl] at z
  refine ⟨?_,by linarith only [z,v.gap],by linarith only [z,v.gap]⟩
  unfold leftChange rightChange at z
  linarith only [z]

theorem outer_share (v : Genuine f g L s t h) (e : AtShares f g s t h θ 1) :
    f s + g t = h ∧ h < f (s-h) + g (t-h) ∧
    leftChange f s t h + rightChange g s t h < 0 := by
  have z := (split_changes v e).2.2
  rw [Set.Icc.coe_one,one_mul] at z
  have a : leftChange f s t h + rightChange g s t h < 0 := by linarith only [z,v.gap]
  refine ⟨by linarith only [z],?_,a⟩
  unfold leftChange rightChange at z a
  linarith only [z,a]

theorem equal_share (v : Genuine f g L s t h) (e : AtShares f g s t h halfShare η) :
    leftChange f s t h = rightChange g s t h := by
  have a := (split_changes v e).1
  rw [show (halfShare : ℝ) = 1/2 from rfl] at a
  linarith only [a]

variable {X : Type*} [MetricSpace X] {S T : X → ℝ} {K : Set (X × I)}

theorem ContactFamily.hit (d : ContactFamily f g L S T K) (θ η : I) :
    ∃ p ∈ K, testAt f g L S T p θ η :=
  d.tests (fun _ => θ) (fun _ => η) continuous_const continuous_const

def direction (f g : ℝ → ℝ) (s t h : ℝ) (θ : I) : Prop :=
  leftChange f s t h = (θ : ℝ)*(leftChange f s t h + rightChange g s t h)

/-- Even a position-dependent first share can be kept fixed. The
remaining test is still arbitrary on a connected subset. -/
theorem ContactFamily.slice (d : ContactFamily f g L S T K)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T)
    {u : X × I → I} (cu : Continuous u) :
    ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, direction f g (S p.1) (T p.1) (gapAt f g L S T p) (u p)) ∧
      ∀ v : X × I → I, Continuous v → ∃ p ∈ C, testAt f g L S T p (u p) (v p) := by
  let H := gapAt f g L S T
  let A := fun p : X × I => leftChange f (S p.1) (T p.1) (H p)
  let B := fun p : X × I => rightChange g (S p.1) (T p.1) (H p)
  let Z := fun p : X × I => H p - (f (S p.1) + g (T p.1))
  have ch : Continuous H := gap_cont cf cg cs ct L
  have ca : Continuous A := by unfold A leftChange; fun_prop
  have cb : Continuous B := by unfold B rightChange; fun_prop
  have cz : Continuous Z := by unfold Z; fun_prop
  let D := {p ∈ K | A p = (u p : ℝ) * (A p + B p)}
  have sub : D ⊆ K := fun _ h => h.1
  have cd : IsClosed D := d.compact.isClosed.inter (isClosed_eq ca
    ((continuous_subtype_val.comp cu).mul (ca.add cb)))
  let R := fun (p : X × I) (_ η : I) => testAt f g L S T p (u p) η
  have hit : Forces D R := by
    intro _ v _ cv
    obtain ⟨p,hp,e⟩ := d.tests u v cu cv
    exact ⟨p,⟨hp,(split_changes (d.genuine p hp) e).1⟩,e⟩
  obtain ⟨C,sc,kc,nc,hc⟩ := component (R := R) (d.compact.of_isClosed_subset cd sub)
    (fun _ _ _ cv => shares_closed cd ca cb cz cu cv) hit
  exact ⟨C,sc.trans sub,kc,nc,fun _ hp => (sc hp).2,
    fun v cv => hc (fun _ => 0) v continuous_const cv⟩

/-- One compact connected family keeps A zero, from the outer
three-contact placement through an inner one to a profile step. -/
theorem ContactFamily.left_slice (d : ContactFamily f g L S T K)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T) :
    ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, leftChange f (S p.1) (T p.1) (gapAt f g L S T p) = 0) ∧
      ∀ η : I, ∃ p ∈ C, testAt f g L S T p 0 η := by
  obtain ⟨C,sc,kc,nc,dir,hit⟩ := d.slice cf cg cs ct (u := fun _ => 0) continuous_const
  exact ⟨C,sc,kc,nc,fun p hp => by simpa [direction] using dir p hp,
    fun η => hit (fun _ => η) continuous_const⟩

theorem ContactFamily.right_slice (d : ContactFamily f g L S T K)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T) :
    ∃ C ⊆ K, IsCompact C ∧ IsConnected C ∧
      (∀ p ∈ C, rightChange g (S p.1) (T p.1) (gapAt f g L S T p) = 0) ∧
      ∀ η : I, ∃ p ∈ C, testAt f g L S T p 1 η := by
  obtain ⟨C,sc,kc,nc,dir,hit⟩ := d.slice cf cg cs ct (u := fun _ => 1) continuous_const
  refine ⟨C,sc,kc,nc,?_,fun η => hit (fun _ => η) continuous_const⟩
  intro p hp
  have e := dir p hp
  unfold direction at e
  rw [Set.Icc.coe_one,one_mul] at e
  linarith only [e]

end SquarePeg.ArcReturn.PairedDepths
end
