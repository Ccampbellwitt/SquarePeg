import SquarePeg.ArcReturnSlab
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence Filter
open scoped Topology

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ}

def Directed (b : Bool) (p : Circle × Circle) :=
  if b then 0 < py p.1 ∧ py p.2 < 0 else py p.1 < 0 ∧ 0 < py p.2

def InsidePairs (γ : Circle → ℂ) (ρ : ℂ → ℝ) (k : ℝ) (b : Bool) (K : Set (Circle × Circle)) :=
  IsConnected K ∧ ∀ p ∈ K, Directed b p ∧ Inner ρ k (γ p.1) (γ p.2) ∧
    px p.1 * py p.2 - py p.1 * px p.2 ≤ 0

theorem choose_order {K : Set (Circle × Circle)} (con : IsConnected K)
    (ax : ∀ p ∈ K, py p.1 ≠ 0 ∧ py p.2 ≠ 0)
    {z : Circle} (mid : (z, rot z (1/2)) ∈ K) :
    ∃ b : Bool, ∀ p ∈ K, Directed b p := by
  have t : py (rot z (1/2)) = -py z := by rw [py,opposite,Complex.neg_im]; rfl
  have u : Continuous fun p : Circle × Circle => py p.1 := py_c.comp continuous_fst
  have v : Continuous fun p : Circle × Circle => py p.2 := py_c.comp continuous_snd
  rcases lt_or_gt_of_ne (ax _ mid).1 with h|h
  · refine ⟨false,fun p hp => ?_⟩
    change py p.1 < 0 ∧ 0 < py p.2
    constructor
    · by_contra! e
      obtain ⟨w,hw,ew⟩ := con.isPreconnected.intermediate_value mid hp u.continuousOn
        (show (0:ℝ) ∈ Icc (py z) (py p.1) from ⟨h.le,e⟩)
      exact (ax w hw).1 ew
    · by_contra! e
      obtain ⟨w,hw,ew⟩ := con.isPreconnected.intermediate_value hp mid v.continuousOn
        (show (0:ℝ) ∈ Icc (py p.2) (py (rot z (1/2))) from ⟨e,by rw [t]; exact neg_nonneg.mpr h.le⟩)
      exact (ax w hw).2 ew
  refine ⟨true,fun p hp => ?_⟩
  change 0 < py p.1 ∧ py p.2 < 0
  constructor
  · by_contra! e
    obtain ⟨w,hw,ew⟩ := con.isPreconnected.intermediate_value hp mid u.continuousOn
      (show (0:ℝ) ∈ Icc (py p.1) (py z) from ⟨e,h.le⟩)
    exact (ax w hw).1 ew
  · by_contra! e
    obtain ⟨w,hw,ew⟩ := con.isPreconnected.intermediate_value mid hp v.continuousOn
      (show (0:ℝ) ∈ Icc (py (rot z (1/2))) (py p.2) from ⟨by rw [t]; exact neg_nonpos.mpr h.le,e⟩)
    exact (ax w hw).2 ew

theorem directed_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    (s : SplitSlab γ) (o : OpenSlab ρ) {r : ℝ} (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ (b : Bool) (m z : Circle) (K : Set (Circle × Circle)), InsidePairs γ ρ k b K ∧
      (m,rot m (1/2)) ∈ K ∧ (z,rot z r) ∈ K := by
  obtain ⟨S,cn,ok,onto⟩ := upper_band c inj cr bd miss wrap kp rh rp
  let J := Icc ((1:ℝ)/2) r
  let f := fun p : J × Circle => (p.2,rot p.2 p.1.val)
  have cf : Continuous f := continuous_snd.prodMk
    (rot_c continuous_snd (continuous_subtype_val.comp continuous_fst))
  have cc := cn.image f cf.continuousOn
  obtain ⟨m,hm⟩ := onto ⟨_,le_rfl,rh⟩
  obtain ⟨z,hz⟩ := onto ⟨_,rh,le_rfl⟩
  have mid : (m,rot m (1/2)) ∈ f '' S := ⟨_,hm,rfl⟩
  have a (p : Circle × Circle) (hp : p ∈ f '' S) :
      Inner ρ k (γ p.1) (γ p.2) ∧ px p.1 * py p.2 - py p.1 * px p.2 ≤ 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    refine ⟨ok q hq,?_⟩
    simp only [f,chord_eq]
    exact sine_sign q.1.property.1 (q.1.property.2.trans_lt rp)
  obtain ⟨b,h⟩ := choose_order cc (fun p hp => no_axis s o (a p hp).1 (a p hp).2) mid
  exact ⟨b,m,z,_,⟨cc,fun p hp => ⟨h p hp,a p hp⟩⟩,mid,⟨_,hz,rfl⟩⟩

def Reaches (γ : Circle → ℂ) (ρ : ℂ → ℝ) (k : ℝ) (b : Bool) (m z : Circle) :=
  ∀ δ : ℝ, 0 < δ → ∃ (a v : Circle) (r : ℝ) (K : Set (Circle × Circle)), InsidePairs γ ρ k b K ∧
    (a,rot a (1/2)) ∈ K ∧ (v,rot v r) ∈ K ∧
    dist (a,v,rot v r) (m,z,z) < δ

theorem reach (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    (s : SplitSlab γ) (o : OpenSlab ρ) :
    ∃ b m z, Reaches γ ρ k b m z := by
  let e := fun n : ℕ => (1 / ((n:ℝ)+1))/2
  let r := fun n => 1-e n
  have hp (n : ℕ) : r n < 1 := by
    have p : 0 < e n := by unfold e; positivity
    unfold r; linarith
  have hh (n : ℕ) : 1/2 ≤ r n := by
    have p : e n ≤ 1/2 :=
      div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
        (by simp)) (by norm_num)
    unfold r; linarith
  choose b m z K hk using fun n => directed_band c inj cr bd miss wrap kp s o (hh n) (hp n)
  obtain ⟨u,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq
    (fun n => mem_univ (b n,m n,z n))
  have lim1 : Tendsto (fun n => b (φ n)) atTop (𝓝 u.1) := lim.fst_nhds
  have eb := lim1.eventually (isOpen_discrete {u.1} |>.eventually_mem (mem_singleton _))
  have ed : Tendsto (e ∘ φ) atTop (𝓝 0) := by
    simpa [e,Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)).comp hφ.tendsto_atTop
  have rd : Tendsto (r ∘ φ) atTop (𝓝 1) := by
    simpa [r,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub ed
  have f : Continuous fun p : Circle × ℝ => rot p.1 p.2 := rot_c continuous_fst continuous_snd
  have vd : Tendsto (fun n => rot (z (φ n)) (r (φ n))) atTop (𝓝 u.2.2) := by
    have w := (f.tendsto (u.2.2,1)).comp (lim.snd_nhds.snd_nhds.prodMk_nhds rd)
    simpa [Function.comp_def,rot,Circle.exp_two_pi] using w
  have h := lim.snd_nhds.fst_nhds.prodMk_nhds (lim.snd_nhds.snd_nhds.prodMk_nhds vd)
  refine ⟨u.1,u.2.1,u.2.2,fun δ dp => ?_⟩
  obtain ⟨n,en,hn⟩ := (eb.and (Metric.tendsto_nhds.mp h δ dp)).exists
  change b (φ n) = u.1 at en
  rw [← en]
  exact ⟨_,_,_,_,(hk (φ n)).1,(hk (φ n)).2.1,(hk (φ n)).2.2,hn⟩
end SquarePeg.ArcReturn
