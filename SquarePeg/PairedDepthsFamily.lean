import SquarePeg.PairedDepthsLift

/-!
# The contact family on a common pair of graphs

In this module the path of outer marks can be any continuous
parametrization on a compact connected space. The path can lie on
the diagonal or keep just one outer depth fixed. The retreat and
both residuals below are functions of the same point in the product.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set AlignedIncidence ForceComponent
open scoped unitInterval

variable {f g : ℝ → ℝ} {L s t h : ℝ}

def retreat (f g : ℝ → ℝ) (L s t : ℝ) (u : I) : ℝ :=
  f s + g t + L * (u : ℝ)

structure Genuine (f g : ℝ → ℝ) (L s t h : ℝ) : Prop where
  box : (s,t) ∈ chart L
  pos : 0 < h
  depth : h < min s t
  outer : f s + g t ≤ h
  left : leftChange f s t h ≤ 0
  right : rightChange g s t h ≤ 0
  gap : 0 < h - (f s+g t) - (leftChange f s t h + rightChange g s t h)

theorem past_left (hf : InCone f) (recF : RecordAt f s)
    (le : t ≤ s) (hn : 0 ≤ h) : 0 ≤ leftChange f s t h := by
  have ord : f (s-h) ≤ f s := by
    rcases le_or_gt (s-h) 0 with v|v
    · rw [hf.1 _ v]
      exact nonnegative_height hf _
    exact recF _ ⟨v.le,by linarith⟩
  unfold leftChange
  linarith

theorem past_right (hg : InCone g) (recG : RecordAt g t)
    (le : s ≤ t) (hn : 0 ≤ h) : 0 ≤ rightChange g s t h := by
  have e := past_left hg recG le hn
  unfold leftChange at e
  unfold rightChange
  linarith

theorem outer_no_zero (w : CornerLift (outerVector f g) L) (c : (s,t) ∈ chart L)
    (a : leftChange f s t (f s+g t) = 0) (b : rightChange g s t (f s+g t) = 0) :
    False := by
  apply w.nonzero _ c
  change coords (leftChange f s t (f s+g t)) (rightChange g s t (f s+g t)) = 0
  simp [a,b,coords]

theorem genuine_of_signs (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (c : (s,t) ∈ chart L)
    (out : f s + g t ≤ h) (a : leftChange f s t h ≤ 0)
    (b : rightChange g s t h ≤ 0) : Genuine f g L s t h := by
  have p := chart_positive hf hg c
  refine ⟨c,p.trans_le out,genuine_negative hf hg p a b,out,a,b,?_⟩
  by_contra! no
  have e : h = f s+g t := by linarith
  subst h
  exact outer_no_zero w c (by linarith) (by linarith)

variable {X : Type*} [MetricSpace X] {S T : X → ℝ} {a b : X}

def AtShares (f g : ℝ → ℝ) (s t h : ℝ) (θ η : I) : Prop :=
  Shares (leftChange f s t h) (rightChange g s t h) (h-(f s+g t)) θ η

def gapAt (f g : ℝ → ℝ) (L : ℝ) (S T : X → ℝ) (p : X × I) :=
  retreat f g L (S p.1) (T p.1) p.2

def testAt (f g : ℝ → ℝ) (L : ℝ) (S T : X → ℝ) (p : X × I) :=
  AtShares f g (S p.1) (T p.1) (gapAt f g L S T p)

structure ContactFamily (f g : ℝ → ℝ) (L : ℝ) (S T : X → ℝ) (K : Set (X × I)) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  genuine : ∀ p ∈ K, Genuine f g L (S p.1) (T p.1) (gapAt f g L S T p)
  tests : Forces K (testAt f g L S T)

theorem gap_cont (cf : Continuous f) (cg : Continuous g)
    (cs : Continuous S) (ct : Continuous T) (L : ℝ) :
    Continuous (gapAt f g L S T) := by
  unfold gapAt retreat
  fun_prop

theorem CornerLift.edge_high (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (c : (s,t) ∈ chart L)
    (sp : 0 < s) (edge : ∀ h, 0 ≤ h → 0 ≤ leftChange f s t h) :
    southwest < w.angle (s,t) := by
  apply w.high ⟨sp,c.1.2⟩ c.2.1
  intro y hy
  have z := edge (f s + g y) (add_nonneg (nonnegative_height hf _) (nonnegative_height hg _))
  simp only [outerVector,changes,coords_re]
  unfold leftChange at z ⊢
  linarith [hy.2]

theorem CornerLift.edge_low (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (c : (s,t) ∈ chart L)
    (tp : 0 < t) (edge : ∀ h, 0 ≤ h → 0 ≤ rightChange g s t h) :
    w.angle (s,t) < southwest := by
  apply w.low ⟨tp,c.2.1.2⟩ c.1
  intro y hy
  have z := edge (f y + g t) (add_nonneg (nonnegative_height hf _) (nonnegative_height hg _))
  simp only [outerVector,changes,coords_im]
  unfold rightChange at z ⊢
  linarith [hy.2]

/-- All shares, including both endpoint tests, occur in a single
compact connected family of genuine placements. -/
theorem contact_family [CompactSpace X] [PreconnectedSpace X]
    (w : CornerLift (outerVector f g) L) (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (cs : Continuous S) (ct : Continuous T)
    (box : ∀ x, (S x,T x) ∈ chart L) (sp : 0 < S a) (tp : 0 < T b)
    (left : ∀ h, 0 ≤ h → 0 ≤ leftChange f (S a) (T a) h)
    (right : ∀ h, 0 ≤ h → 0 ≤ rightChange g (S b) (T b) h) :
    ∃ K, ContactFamily f g L S T K := by
  let H := gapAt f g L S T
  let A := fun p : X × I => leftChange f (S p.1) (T p.1) (H p)
  let B := fun p : X × I => rightChange g (S p.1) (T p.1) (H p)
  let Z := fun p : X × I => H p - (f (S p.1) + g (T p.1))
  have ch : Continuous H := gap_cont cf cg cs ct L
  have ca : Continuous A := by unfold A leftChange; fun_prop
  have cb : Continuous B := by unfold B rightChange; fun_prop
  have cz : Continuous Z := by unfold Z; fun_prop
  have lp : 0 < L := sp.trans_le (box a).1.2
  have zn (p : X × I) : 0 ≤ Z p := by
    unfold Z H gapAt retreat
    rw [add_sub_cancel_left]
    exact mul_nonneg lp.le p.2.property.1
  have hp (p : X × I) : f (S p.1) + g (T p.1) ≤ H p := sub_nonneg.mp (zn p)
  have hn (p : X × I) : 0 ≤ H p := (chart_positive hf hg (box _)).le.trans (hp p)
  have at0 (x : X) : H (x,0) = f (S x)+g (T x) := by simp [H,gapAt,retreat]
  have z0 (x : X) : Z (x,0) = 0 := by simp [Z,at0]
  have ne (x : X) : A (x,0) = 0 → B (x,0) = 0 → False := by
    simp only [A,B,at0]
    exact outer_no_zero w (box x)
  let φ : X → ℝ := fun x => w.angle (S x,T x)
  have cφ : Continuous φ := w.continuous.comp_continuous (cs.prodMk ct) box
  have base (x : X) : Circle.exp (φ x) = bearing (coords (A (x,0)) (B (x,0))) := by
    simp only [A,B,at0]
    exact w.lift _ (box x)
  have lid (x : X) : 0 ≤ A (x,1) + B (x,1) := by
    have pos := chart_positive hf hg (box x)
    have big : L ≤ H (x,1) := by
      simp only [H,gapAt,retreat,Set.Icc.coe_one,mul_one]
      linarith
    have h1 := hf.1 _ (sub_nonpos.mpr ((box x).1.2.trans big))
    have h2 := hg.1 _ (sub_nonpos.mpr ((box x).2.1.2.trans big))
    simp only [A,B,leftChange,rightChange,h1,h2]
    linarith
  obtain ⟨K,sub,ck,nk,hit⟩ := shares_component ca cb cz zn z0 ne cφ base
    (a := a) (b := b) (w.edge_high hf hg (box a) sp left)
    (w.edge_low hf hg (box b) tp right)
    (fun u => left _ (hn (a,u))) (fun u => right _ (hn (b,u))) lid
  exact ⟨K,ck,nk,fun p e => genuine_of_signs w hf hg (box _) (hp p)
    (sub e).1 (sub e).2,hit⟩

end SquarePeg.ArcReturn.PairedDepths
end
