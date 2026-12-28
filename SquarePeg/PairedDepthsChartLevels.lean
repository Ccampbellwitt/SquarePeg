import SquarePeg.PairedDepthsChart
import SquarePeg.PairedDepthsActionBand

/-! # Failed shortenings and exact levels for continuous signed-shift rules

The test of the action can use the entire physical placement. Its top
constraint uses the primitive of the prescribed rule without tapering.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftChart
open Lattice Set

variable {f g F G θ : ℝ → ℝ} {T L : ℝ} {P : ShiftChart}

theorem forced (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (v : P.Valid T) (tl : 12*T ≤ L) : Failed (P.action F G T) (P.gradient f g T) := by
  have reg := regular w hf hg cf cg e j v (by linarith only [tl,v.pos])
  obtain ⟨m,sel⟩ := selected_of_outer w hf hg cf cg v.pos tl reg
    (point_cont v) (tangent hf hg v)
  exact reg.failure sel (rail hf hg cf cg e j v)

/-- The physical cut parameter, on which the test is prescribed at the top. -/
def signedCut (θ : ℝ → ℝ) (p : DepthTriple) :=
  p.2.1 - ∫ z in (0:ℝ)..(p.2.1-p.1), θ z

theorem signedCut_const (r : ℝ) (p : DepthTriple) :
    signedCut (fun _ => r) p = r*p.1 + (1-r)*p.2.1 := by
  rw [signedCut,intervalIntegral.integral_const,smul_eq_mul]
  ring

/-- Use the untapered coordinates to extend the action test to the full box.
Only the coordinates of the selected tangencies enter the conclusion. -/
private def testPoint (T : ℝ) (θ : ℝ → ℝ) (x : Vec) : DepthTriple :=
  let d := terrainShift T x
  let t := T*x 0 + ∫ z in (0:ℝ)..d, θ z
  (t-d,t,terrainH T x)

private theorem testPoint_cont (T : ℝ) (ct : Continuous θ) :
    Continuous (testPoint T θ) := by
  have ci : Continuous (fun d : ℝ => ∫ z in (0:ℝ)..d, θ z) := by
    apply continuous_iff_continuousAt.mpr
    intro d
    exact (intervalIntegral.integral_hasDerivAt_right (ct.intervalIntegrable 0 d)
      (ct.stronglyMeasurableAtFilter _ _) ct.continuousAt).continuousAt
  have cs : Continuous (terrainShift T) := by unfold terrainShift; fun_prop
  have h := ci.comp cs
  change Continuous (fun x => ∫ z in (0:ℝ)..terrainShift T x, θ z) at h
  unfold testPoint terrainH
  fun_prop

private theorem testPoint_cut (T : ℝ) (θ : ℝ → ℝ) (x : Vec) :
    signedCut θ (testPoint T θ x) = T*x 0 := by
  simp only [signedCut,testPoint,sub_sub_cancel,add_sub_cancel_right]

private theorem testPoint_eq (tp : 0 < T) {x : Vec} (h : |terrainShift T x| < T) :
    testPoint T θ x = (prescribed T θ).point T x := by
  simp only [testPoint,point,left,right,prescribed_u tp θ h.le]

theorem action_point (P : ShiftChart) (F G : ℝ → ℝ) (T : ℝ) (x : Vec) :
    depthAction F G (P.point T x) = P.action F G T x := by
  simp only [depthAction,point,diff,action]

/-- One positive depth floor and one interval of action levels work for every continuous
share. For each test one connected family reaches equality and the top cut. -/
theorem prescribed_trace (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (tp : 0 < T) (tl : 12*T ≤ L) :
    ∃ δ ∈ Ioo 0 T, ∃ d > (0 : ℝ), ∀ θ : ℝ → ℝ, Continuous θ → (∀ z, θ z ∈ Icc 0 1) →
      ∀ c ∈ Icc 0 d, ∀ R : DepthTriple → ℝ, Continuous R → (∀ p, c ≤ R p) →
      (∀ p, signedCut θ p = T → R p = c) →
      ∃ C ⊆ innerBand f g δ (2*T), IsCompact C ∧ IsConnected C ∧
        (∀ p ∈ C, NonnegativeInner f g p ∧ 0 < outerGap f g p ∧
          |p.2.1-p.1| < T ∧ signedCut θ p ∈ Ioc (δ/2) T ∧
          tangentGap f g p.1 p.2.1 p.2.2 (θ (p.2.1-p.1)) = 0 ∧
          R p ≤ depthAction F G p) ∧
        (∃ p ∈ C, depthAction F G p = R p) ∧ ∃ p ∈ C, signedCut θ p = T := by
  obtain ⟨b,d,dp,all⟩ := passage hf hg cf cg e j tp
  obtain ⟨lift⟩ := inherit_inner w hf hg cf cg (show 0 < 4*T by positivity) (by linarith)
  obtain ⟨δ,hδ,apart⟩ := exit_band_separation lift hf hg cf cg tp (by linarith)
  refine ⟨δ,hδ,d,dp,?_⟩
  intro θ ct rng c hc R cr lower wall
  let Q := prescribed T θ
  have v : Q.Valid T := prescribed_valid tp ct rng
  have reg := regular w hf hg cf cg e j v (by linarith only [tl,tp])
  obtain ⟨m,sel⟩ := selected_of_outer w hf hg cf cg tp tl reg (point_cont v) (tangent hf hg v)
  have path := all Q v
  have h : Passage (Q.action F G T) b c :=
    ⟨path.low,path.high,fun x hx z => hc.2.trans_lt (path.ends x hx z),
      fun x hx a z => hc.2.trans_lt (path.rail x hx a z)⟩
  have cp := testPoint_cont T ct
  obtain ⟨S,sub,k,n,⟨x,hx,eq⟩,⟨y,hy,a⟩⟩ :=
    component_at_test reg sel h hc.1 (cr.comp cp) (fun _ _ => lower _)
      (fun z _ hz => wall _ (by rw [testPoint_cut,hz,mul_one]))
  have marks (z : Vec) (hz : z ∈ S) : testPoint T θ z = Q.point T z := by
    obtain ⟨dom,tg,nn,_⟩ := sub hz
    exact testPoint_eq tp (shift_lt hf hg v dom tg (sel.inside z dom nn).2.2.2)
  have data (z : Vec) (hz : z ∈ S) :
      NonnegativeInner f g (Q.point T z) ∧ T*z 0 ≤ cutoff (Q.point T z) ∧
      cutoff (Q.point T z) ≤ 2*(T*z 0) ∧ cutoff (Q.point T z) ≤ 2*T := by
    obtain ⟨dom,tg,nn,_⟩ := sub hz
    obtain ⟨i,l,u⟩ := (tangent hf hg v dom tg (sel.inside z dom nn).2.2.2).2.2.2
    exact ⟨i,l,u,by linarith only [u,mul_le_of_le_one_right tp.le (dom 0).2]⟩
  have bound (z : Vec) (hz : z ∈ S) : δ < cutoff (Q.point T z) := by
    have topY := (data y hy).2.1
    rw [a,mul_one] at topY
    apply lt_of_not_ge
    intro low
    apply apart (Q.point T '' S) (k.image (point_cont v))
      (n.image _ (point_cont v).continuousOn) _ _ ⟨z,hz,rfl⟩ _ ⟨y,hy,rfl⟩ low topY
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(data u hu).1,by linarith only [(data u hu).2.2.2]⟩
  refine ⟨testPoint T θ '' S,?_,k.image cp,n.image _ cp.continuousOn,?_,
    ⟨_,⟨x,hx,rfl⟩,?_⟩,⟨_,⟨y,hy,rfl⟩,?_⟩⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [marks z hz]
    exact ⟨⟨(bound z hz).le,(data z hz).2.2.2⟩,(data z hz).1⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨dom,tg,nn,hi⟩ := sub hz
    have pos := (sel.inside z dom nn).2.2.2
    obtain ⟨lt,_,o,gap⟩ := prescribed_data hf hg v dom tg pos
    have lo : δ/2 < T*z 0 := by linarith only [bound z hz,(data z hz).2.2.1]
    rw [testPoint_cut,marks z hz,action_point]
    change R (testPoint T θ z) ≤ Q.action F G T z at hi
    rw [marks z hz] at hi
    exact ⟨(data z hz).1,sub_pos.mpr o,lt,⟨lo,mul_le_of_le_one_right tp.le (dom 0).2⟩,gap,hi⟩
  · exact (congrArg (depthAction F G) (marks x hx)).trans ((action_point Q F G T x).trans eq)
  rw [testPoint_cut,a,mul_one]

end SquarePeg.ArcReturn.PairedDepths.ShiftChart
end
