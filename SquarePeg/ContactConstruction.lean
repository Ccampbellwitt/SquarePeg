import SquarePeg.ContactContinuity
import SquarePeg.LocalCutoff

namespace SquarePeg

theorem contact_fixed_point_all (T : ℝ → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (hc1 : c < 1) (hcont : Continuous T)
    (hLip : ∀ x y, |T x-T y| ≤ c*|x-y|) :
    ∃ l, T l=l := by
  rcases lt_trichotomy (T 0) 0 with h | h | h
  · let S : ℝ → ℝ := fun x => -T (-x)
    have hs : Continuous S := (hcont.comp continuous_neg).neg
    have hs0 : 0 < S 0 := by simpa [S] using neg_pos.mpr h
    have hsl : ∀ x y, |S x-S y| ≤ c*|x-y| := by
      intro x y
      have hh := hLip (-x) (-y)
      rw [show -x - -y = -(x-y) by ring, abs_neg] at hh
      dsimp [S]
      rw [show -T (-x) - -T (-y) = -(T (-x)-T (-y)) by ring, abs_neg]
      exact hh
    obtain ⟨l,hl,_⟩ := contact_positive_fixed_point S c hc hc1 hs0 hs hsl
    refine ⟨-l,?_⟩
    change -T (-l)=l at hl
    linarith
  · exact ⟨0,h⟩
  · obtain ⟨l,hl,_⟩ := contact_positive_fixed_point T c hc hc1 h hcont hLip
    exact ⟨l,hl⟩

theorem contact_function_exists (f g : ℝ → ℝ) (e : ℝ)
    (he : 0 ≤ e) (he1 : e < 1)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hfg : f 0=g 0) (hsep : ∀ x, 0 < x → g x < f x) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L 0=0 ∧
      (∀ x, 0 < x → 0 < L x) ∧
      (∀ x, contactOperator f g x (L x)=L x) := by
  have he2 : e*e < 1 := by
    nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
  have hLip : ∀ a l k, |contactOperator f g a l-contactOperator f g a k| ≤
      (e*e)*|l-k| := fun a l k => contactOperator_bound f g a l k e e he hf hg
  have ht : ∀ a, Continuous (contactOperator f g a) := by
    intro a
    exact (show LipschitzWith ⟨e*e,mul_nonneg he he⟩ (contactOperator f g a) from by
      apply LipschitzWith.of_dist_le_mul
      intro l k
      simpa [Real.dist_eq] using hLip a l k).continuous
  have hex : ∀ a, ∃ l, contactOperator f g a l=l := fun a =>
    contact_fixed_point_all _ _ (mul_nonneg he he) he2 (ht a) (hLip a)
  choose L hL using hex
  refine ⟨L,contact_continuous f g L e he he1 hf hg hL,?_,?_,hL⟩
  · have hz : contactOperator f g 0 0=0 := by simp [contactOperator,hfg]
    have hh := hLip 0 (L 0) 0
    simp only [hL 0,hz,sub_zero] at hh
    have hnon := abs_nonneg (L 0)
    have hprod := mul_nonneg (sub_nonneg.mpr he2.le) hnon
    by_contra hn
    have hstrict := mul_pos (sub_pos.mpr he2) (abs_pos.mpr hn)
    nlinarith only [hh,hstrict]
  · intro a ha
    have hz : 0 < contactOperator f g a 0 := by
      simpa [contactOperator] using sub_pos.mpr (hsep a ha)
    exact (contact_fixed_point_bounds _ _ _ (mul_nonneg he he) he2 hz
      (hLip a) (hL a)).1


theorem graph_positive_cutoff (F G g : ℝ → ℝ) (e K J : ℝ)
    (he : 0 ≤ e) (he1 : e < 1)
    (hf : ∀ x y, |(F x-G x)-(F y-G y)| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hF : ∀ x y, |F x-F y| ≤ K*|x-y|)
    (hG : ∀ x y, |G x-G y| ≤ J*|x-y|)
    (hmonoF : ∀ x y z, x < y → y < z →
      secantSlope F x y ≤ secantSlope F y z)
    (hmonoG : ∀ x y z, x < y → y < z →
      secantSlope G x y ≤ secantSlope G y z)
    (hfg : F 0-G 0=g 0)
    (hsep : ∀ x, 0 < x → g x < F x-G x) :
    ∃ L : ℝ → ℝ, Continuous L ∧ L 0=0 ∧
      (∀ x, 0 < x → 0 < L x) ∧
      (∀ x, contactOperator (fun y => F y-G y) g x (L x)=L x) ∧
      (∀ A, 0 < A → ∃ x, 0 < x ∧ x < A ∧
        0 < cutoffDefect (fun y => F y-G y) g L x) := by
  obtain ⟨L,hc,h0,hpos,hcontact⟩ :=
    contact_function_exists (fun y => F y-G y) g e he he1 hf hg hfg hsep
  refine ⟨L,hc,h0,hpos,hcontact,?_⟩
  intro A hA
  exact local_positive_cutoff F G g L e K J A he he1 hA hf hg hF hG
    hmonoF hmonoG h0 hc hpos (fun x _ => hcontact x)

end SquarePeg


namespace SquarePeg

/-- A contact based at a positive cusp coordinate stays on its original
graph chart whenever the chart extends beyond three times that coordinate.
The assumptions are only Lipschitz bounds, a common cusp, and a positive
branch gap. No bounded variation or topological conclusion is used. -/
theorem contact_chart_confinement (f g : ℝ → ℝ) (e a l R : ℝ)
    (he : 0 ≤ e) (hehalf : e ≤ 1/2)
    (ha : 0 < a) (hR : 3*a < R)
    (hf : ∀ x y, |f x-f y| ≤ e*|x-y|)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hfg : f 0=g 0) (hsep : g a < f a)
    (hfix : contactOperator f g a l=l) :
    0 < l ∧ l ≤ 4*a/3 ∧
      a ∈ Set.Ioo 0 R ∧ (a+l) ∈ Set.Ioo 0 R ∧
      (a+f (a+l)-f a) ∈ Set.Ioo 0 R ∧
      (a+l+f (a+l)-f a) ∈ Set.Ioo 0 R := by
  have hs : e*e ≤ (1/2:ℝ)*(1/2:ℝ) :=
    mul_le_mul hehalf hehalf he (by norm_num)
  have hs1 : e*e < 1 := by linarith
  have hz : 0 < contactOperator f g a 0 := by
    simpa [contactOperator] using sub_pos.mpr hsep
  obtain ⟨hl, _, hwidth⟩ :=
    contact_fixed_point_bounds (contactOperator f g a) (e*e) l
      (mul_nonneg he he) hs1 hz
      (fun x y => contactOperator_bound f g a x y e e he hf hg) hfix
  have hfa := hf a 0
  have hga := hg a 0
  rw [sub_zero, abs_of_pos ha] at hfa hga
  have hgap : f a-g a ≤ a := by
    have hm := mul_le_mul_of_nonneg_right hehalf ha.le
    linarith only [(abs_le.mp hfa).2, (abs_le.mp hga).1, hfg, hm]
  have hb : (1-e*e)*l ≤ a := by
    have hh : contactOperator f g a 0 = f a-g a := by simp [contactOperator]
    rw [hh] at hwidth
    exact hwidth.trans hgap
  have hm := mul_le_mul_of_nonneg_right hs hl.le
  have hla : l ≤ 4*a/3 := by nlinarith only [hb, hm]
  have hq := hf (a+l) a
  rw [show a+l-a=l by ring, abs_of_pos hl] at hq
  have hq2 : |f (a+l)-f a| ≤ l/2 := by
    have hh := mul_le_mul_of_nonneg_right hehalf hl.le
    linarith only [hq, hh]
  obtain ⟨hql,hqu⟩ := abs_le.mp hq2
  refine ⟨hl, hla, ⟨ha, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩

/-- At an exact first contact the second-contact defect is the difference
of the vertical increments on the two branches. -/
theorem cutoff_defect_increment (f g L : ℝ → ℝ) (a : ℝ)
    (hfix : contactOperator f g a (L a)=L a) :
    cutoffDefect f g L a =
      (f (a+L a)-f a) -
      (g (a+L a+f (a+L a)-f a)-g (a+f (a+L a)-f a)) := by
  unfold cutoffDefect contactOperator at *
  linarith only [hfix]

end SquarePeg


namespace SquarePeg

/-- A quantitative admissible tube about the exact first-contact width.
All four horizontal coordinates stay in the chart, both same-branch
pairs retain their ordering, and the clockwise residual is small relative
to the side. The positive margins may be chosen uniformly on a compact
cutoff interval by the extreme value theorem (separate from this lemma). -/
theorem cusp_tube_admissible (f g : ℝ → ℝ) (a L w u v eta R : ℝ)
    (heta : 0 < eta) (ha : a ∈ Set.Ioo 0 R)
    (hL : 4*eta < L) (htop : a+L < R-3*eta)
    (hb : 3*eta < a+f (a+L)-f a ∧
      a+f (a+L)-f a < R-3*eta)
    (hc : 3*eta < a+L+f (a+L)-f a ∧
      a+L+f (a+L)-f a < R-3*eta)
    (hw : |w| ≤ eta) (hu : |u| ≤ eta) (hv : |v| ≤ eta)
    (hf : ∀ x y, |f x-f y| ≤ |x-y|/2)
    (hg : ∀ x y, |g x-g y| ≤ |x-y|/2)
    (hfix : contactOperator f g a L=L) :
    let l := L+w
    let b := a+f (a+l)-f a+u
    let c := a+l+f (a+l)-f a+v
    0 < l ∧ a+l ∈ Set.Ioo 0 R ∧ b ∈ Set.Ioo 0 R ∧
      c ∈ Set.Ioo 0 R ∧ b < c ∧
      u^2+(g b-f a+l)^2 < l^2+(f (a+l)-f a)^2 := by
  dsimp
  let l := L+w
  let b0 := a+f (a+L)-f a
  let b := a+f (a+l)-f a+u
  let c := a+l+f (a+l)-f a+v
  change 0 < l ∧ a+l ∈ Set.Ioo 0 R ∧ b ∈ Set.Ioo 0 R ∧
    c ∈ Set.Ioo 0 R ∧ b < c ∧
    u^2+(g b-f a+l)^2 < l^2+(f (a+l)-f a)^2
  obtain ⟨hwl,hwu⟩ := abs_le.mp hw
  obtain ⟨hul,huu⟩ := abs_le.mp hu
  obtain ⟨hvl,hvu⟩ := abs_le.mp hv
  have hl : 3*eta < l := by dsimp [l]; linarith only [hL,hwl]
  have hfd := hf (a+l) (a+L)
  rw [show a+l-(a+L)=w by dsimp [l]; ring] at hfd
  have hfd' : |f (a+l)-f (a+L)| ≤ eta/2 := by linarith only [hfd,hw]
  obtain ⟨hfl,hfu⟩ := abs_le.mp hfd'
  have hbd : |b-b0| ≤ 3*eta/2 := by
    dsimp [b,b0]
    rw [show a+f (a+l)-f a+u-(a+f (a+L)-f a)=
      (f (a+l)-f (a+L))+u by ring]
    linarith only [abs_add (f (a+l)-f (a+L)) u,hfd',hu]
  have hgd := hg b b0
  have hgd' : |g b-g b0| ≤ 3*eta/4 := by linarith only [hgd,hbd]
  have hfix' : f a-g b0=L := by
    simpa only [contactOperator,b0] using hfix
  have hy : |g b-f a+l| ≤ 2*eta := by
    rw [show g b-f a+l=(g b-g b0)+w by dsimp [l]; linarith only [hfix']]
    linarith only [abs_add (g b-g b0) w,hgd',hw]
  have hu2 : |u|*|u| ≤ eta*eta :=
    mul_le_mul hu hu (abs_nonneg u) heta.le
  have hy2 : |g b-f a+l|*|g b-f a+l| ≤ (2*eta)*(2*eta) :=
    mul_le_mul hy hy (abs_nonneg _) (by linarith)
  have hu2' : u^2 ≤ eta^2 := by nlinarith only [hu2,sq_abs u]
  have hy2' : (g b-f a+l)^2 ≤ 4*eta^2 := by
    nlinarith only [hy2,sq_abs (g b-f a+l)]
  have hlsq := mul_pos (sub_pos.mpr hl) (show 0 < l+3*eta by linarith)
  refine ⟨by linarith,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linarith only [ha.1,hl,heta]
  · dsimp [l]
    linarith only [htop,hwu,heta]
  · dsimp [b]
    linarith only [hb.1,hfl,hul,heta]
  · dsimp [b]
    linarith only [hb.2,hfu,huu,heta]
  · dsimp [c,l] at *
    linarith only [hc.1,hfl,hwl,hvl,heta]
  · dsimp [c,l] at *
    linarith only [hc.2,hfu,hwu,hvu,heta]
  · dsimp [b,c]
    linarith only [hl,huu,hvl,heta]
  · nlinarith only [hu2',hy2',hlsq,sq_nonneg eta,
      sq_nonneg (f (a+l)-f a)]

end SquarePeg
