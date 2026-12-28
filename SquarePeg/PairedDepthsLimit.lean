import SquarePeg.PairedDepthsSmooth

/-!
# From the smooth top to the full common-cut premise

At fixed T, minimize a continuous error on a compact set of weak
placements. The uniform floor on the failed shortening prevents collapse.
This isolates the unproved input about existence on the smoothed box.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

abbrev CutData := ℝ × ℝ × ℝ × ℝ

def weakSet (f g F G : ℝ → ℝ) (T U m : ℝ) : Set CutData :=
  {p ∈ Icc (0,0,0,m) (U,U,U,U) |
    T ≤ max p.1 p.2.1 ∧ p.2.2.2 ≤ p.2.2.1 ∧
    p.2.2.1 ≤ f p.1 + g p.2.1 ∧ f (p.1-p.2.2.1)+g (p.2.1-p.2.2.1) = p.2.2.1 ∧
    jointMass F G p.1 p.2.1 p.2.2.2 ≤ (p.2.2.2^2-(p.2.1-p.1)^2)/2 ∧
    0 ≤ leftChange f p.1 p.2.1 p.2.2.1 ∧ 0 ≤ rightChange g p.1 p.2.1 p.2.2.1}

def cutError (f g : ℝ → ℝ) (T : ℝ) (p : CutData) : ℝ :=
  max (max p.1 p.2.1 - T)
    (max ((p.2.1-p.1) * leftChange f p.1 p.2.1 p.2.2.1)
      ((p.1-p.2.1) * rightChange g p.1 p.2.1 p.2.2.1))

variable {f g F G : ℝ → ℝ} {T L m ε s t h u : ℝ}

theorem weak_compact (cf : Continuous f) (cg : Continuous g)
    (cF : Continuous F) (cG : Continuous G) (T U m : ℝ) :
    IsCompact (weakSet f g F G T U m) := by
  unfold weakSet jointMass leftChange rightChange
  simp only [Set.setOf_and]
  apply IsCompact.inter_right isCompact_Icc
  apply IsClosed.inter (isClosed_le continuous_const (by fun_prop))
  apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_eq (by fun_prop) (by fun_prop))
  apply IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
  exact (isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_le continuous_const (by fun_prop))

theorem error_cont (cf : Continuous f) (cg : Continuous g) (T : ℝ) :
    Continuous (cutError f g T) := by unfold cutError leftChange rightChange; fun_prop

theorem SmoothTop.weak (d : SmoothTop f g F G T ε s t h u)
    (hf : InCone f) (hg : InCone g) (ep : 0 < ε) (et : ε ≤ T) (mu : m ≤ u) :
    (s,t,h,u) ∈ weakSet f g F G T (2*T) m ∧
      cutError f g T (s,t,h,u) ≤ ε * max 1 (4*T) := by
  obtain ⟨top,sm⟩ := smooth_cut ep d.top
  have mx : max s t ≤ 2*T := by linarith
  obtain ⟨wt,l,r⟩ := weight_control (t-s) ep
  have hp := d.short.trans_le d.bound
  obtain ⟨lt,a,b⟩ := outer_cut_geometry hf hg hp wt.1 wt.2 d.inner d.outer d.tangent
  have sl := (le_max_left s t).trans mx
  have tl := (le_max_right s t).trans mx
  have hn := (lt.trans_le (min_le_left _ _)).le
  have sn := hp.trans_le hn
  have tn := hp.trans (lt.trans_le (min_le_right _ _))
  have width : 0 ≤ f s+g t-h := sub_nonneg.mpr d.outer.le
  have sb : f s+g t-h ≤ 4*T := by linarith [(hf.2 _ sn).2,(hg.2 _ tn).2]
  have topError := mul_le_mul_of_nonneg_left (sb.trans (le_max_right 1 _)) ep.le
  refine ⟨⟨⟨⟨sn.le,tn.le,hp.le,mu⟩,sl,tl,hn.trans sl,d.bound.trans (hn.trans sl)⟩,
    top,d.bound,d.outer.le,d.inner,d.integral,a,b⟩,?_⟩
  obtain ⟨a',b'⟩ := normal_split d.inner d.tangent
  simp only [cutError,a',b',max_le_iff]
  refine ⟨?_,?_,?_⟩
  · linarith only [sm,ep,mul_le_mul_of_nonneg_left (le_max_left 1 (4*T)) ep.le]
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right l width).trans topError
  rw [show s-t = -(t-s) by ring,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right r width).trans topError

theorem weak_exit {U : ℝ} (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (mp : 0 < m) (tl : T ≤ L)
    (wk : (s,t,h,u) ∈ weakSet f g F G T U m)
    (err : cutError f g T (s,t,h,u) ≤ 0) : ExitAt f g F G T s t h u := by
  obtain ⟨box,top,b,o',i,j,a,c⟩ := wk
  simp only [cutError,max_le_iff,sub_nonpos] at err
  have cut : max s t = T := le_antisymm (max_le_iff.mpr err.1) top
  have up : 0 < u := mp.trans_le box.1.2.2.2
  have hp := up.trans_le b
  have gen := genuine_inner_depths hf hg hp i a c
  have strong : h < f s+g t := by
    refine lt_of_le_of_ne o' ?_
    intro eq
    have v : (s,t) ∈ chart L := by
      have q := max_le_iff.mp (cut.trans_le tl)
      have k := lt_min_iff.mp gen
      exact ⟨⟨(hp.trans k.1).le,q.1⟩,⟨(hp.trans k.2).le,q.2⟩,
        add_pos (hp.trans k.1) (hp.trans k.2)⟩
    apply outer_no_zero w v
    · rw [← eq]
      unfold leftChange at a ⊢
      unfold rightChange at c
      linarith only [eq,a,c,i]
    rw [← eq]
    unfold leftChange at a
    unfold rightChange at c ⊢
    linarith only [eq,a,c,i]
  refine ⟨cut,gen,up,b,strong,i,j,a,c,?_,?_⟩
  · intro d
    exact le_antisymm (le_of_not_gt fun gt => (mul_pos d gt).not_le err.2.1) a
  intro d
  have pos : 0 < s-t := by linarith
  exact le_antisymm (le_of_not_gt fun gt => (mul_pos pos gt).not_le err.2.2) c

/-- This is the remaining topological input at one cutoff. Only
arbitrarily fine smoothings are needed. -/
def TopFailures (f g F G : ℝ → ℝ) (T : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε ∈ Ioo 0 δ, ∃ s t h u, SmoothTop f g F G T ε s t h u

theorem exit_of_top_failures (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (hT : T ∈ Ioc 0 L) (fail : TopFailures f g F G T) :
    ∃ s t h u, ExitAt f g F G T s t h u := by
  obtain ⟨m,mp,fl⟩ := short_floor hf hg cf cg e j hT.1 (show T ≤ 2*T by linarith [hT.1])
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  have ck := weak_compact cf cg cF cG T (2*T) m
  let M := max 1 (4*T)
  have pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have approx (δ : ℝ) (dp : 0 < δ) :
      ∃ p ∈ weakSet f g F G T (2*T) m, cutError f g T p < δ := by
    obtain ⟨ε,hε,s,t,h,u,d⟩ := fail (min T (δ/M)) (lt_min hT.1 (div_pos dp pos))
    obtain ⟨et,em⟩ := lt_min_iff.mp hε.2
    obtain ⟨l,r⟩ := smooth_cut hε.1 d.top
    have mu := fl s t u ⟨l,by linarith [hε.1]⟩ d.short d.integral
    obtain ⟨wk,er⟩ := d.weak hf hg hε.1 et.le mu
    exact ⟨_,wk,er.trans_lt ((lt_div_iff₀ pos).mp em)⟩
  obtain ⟨x,hx,_⟩ := approx 1 zero_lt_one
  obtain ⟨p,hp,low⟩ := ck.exists_isMinOn ⟨x,hx⟩ (error_cont cf cg T).continuousOn
  have err : cutError f g T p ≤ 0 := by
    by_contra! gt
    obtain ⟨q,hq,z⟩ := approx (cutError f g T p) gt
    exact z.not_le (low hq)
  exact ⟨p.1,p.2.1,p.2.2.1,p.2.2.2,weak_exit w hf hg mp hT.2 hp err⟩

theorem shared_exits_of_top_failures (w : CornerLift (outerVector f g) L)
    (hf : InCone f) (hg : InCone g) (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    {S : ℝ} (sl : S ≤ L) (fail : ∀ T ∈ Ioc 0 S, TopFailures f g F G T) :
    SharedExits f g F G S :=
  fun T hT => exit_of_top_failures w hf hg cf cg e j ⟨hT.1,hT.2.trans sl⟩ (fail T hT)

end SquarePeg.ArcReturn.PairedDepths
end
