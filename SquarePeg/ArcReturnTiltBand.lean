import SquarePeg.ArcReturnWeighted

/-! On the half-cylinder the endpoints are confined to one ordering of
two open arcs. The two cuts need only be parallel line supports. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence Filter
open scoped Topology

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {l : PairSpace → ℝ}

theorem weighted_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (cl : Continuous l)
    {r : ℝ} (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ S : Set (Icc ((1:ℝ)/2) r × Circle), IsConnected S ∧
      (∀ p ∈ S, Inner ρ (exp (l (p.2,rot p.2 p.1.val))) (γ p.2) (γ (rot p.2 p.1.val))) ∧
      ∀ t, ∃ z, (t,z) ∈ S := by
  let lo : ℝ := 1/2
  have lh : lo ≤ 1/2 := le_rfl
  have lp : 0 < lo := by unfold lo; norm_num
  have lr := lh.trans rh
  haveI : ConnectedSpace (Icc lo r) := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  have m : Icc lo r ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo lp rp

  let J := Icc lo r
  let a : J := ⟨1/2,lh,rh⟩
  let f := fun p : J × Circle => (p.2,rot p.2 p.1.val)
  have cf : Continuous f := continuous_snd.prodMk
    (rot_c continuous_snd (continuous_subtype_val.comp continuous_fst))
  have nz (p : J × Circle) : tilt γ ρ l (f p) ≠ 0 :=
    tilt_ne inj bd miss (p := f p) (rot_ne p.2 (m p.1.property)).symm _
  have ch : Continuous (fun p => bearing (tilt γ ρ l (f p))) :=
    continuous_bearing (tilt_c c cr cf (cl.comp cf)) nz
  obtain ⟨S,_,cn,level,onto⟩ := RelativePhase.spanning_level (a := a) isClosed_empty ch
    (tilt_essential c inj cr bd miss wrap cl) (fun _ e => e.elim)
    (positiveRay 1) (positiveRay_ne one_pos)
  exact ⟨S,cn,fun p hp => read_tilt (nz p) (level p hp),onto⟩

def TiltPairs (γ : Circle → ℂ) (ρ : ℂ → ℝ) (l : PairSpace → ℝ) (b : Bool) (K : Set (Circle × Circle)) :=
  IsConnected K ∧ ∀ p ∈ K, Directed b p ∧ Inner ρ (exp (l p)) (γ p.1) (γ p.2) ∧
    px p.1 * py p.2 - py p.1 * px p.2 ≤ 0

theorem tilt_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (cl : Continuous l)
    (s : SplitSlab γ) (o : OpenSlab ρ) {r : ℝ} (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ (b : Bool) (m z : Circle) (K : Set (Circle × Circle)), TiltPairs γ ρ l b K ∧
      (m,rot m (1/2)) ∈ K ∧ (z,rot z r) ∈ K := by
  obtain ⟨S,cn,ok,onto⟩ := weighted_band c inj cr bd miss wrap cl rh rp
  let J := Icc ((1:ℝ)/2) r
  let f := fun p : J × Circle => (p.2,rot p.2 p.1.val)
  have cf : Continuous f := continuous_snd.prodMk
    (rot_c continuous_snd (continuous_subtype_val.comp continuous_fst))
  have cc := cn.image f cf.continuousOn
  obtain ⟨m,hm⟩ := onto ⟨_,le_rfl,rh⟩
  obtain ⟨z,hz⟩ := onto ⟨_,rh,le_rfl⟩
  have mid : (m,rot m (1/2)) ∈ f '' S := ⟨_,hm,rfl⟩
  have a (p : Circle × Circle) (hp : p ∈ f '' S) :
      Inner ρ (exp (l p)) (γ p.1) (γ p.2) ∧ px p.1 * py p.2 - py p.1 * px p.2 ≤ 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    refine ⟨ok q hq,?_⟩
    simp only [f,chord_eq]
    exact sine_sign q.1.property.1 (q.1.property.2.trans_lt rp)
  obtain ⟨b,h⟩ := choose_order cc (fun p hp => no_axis s o (a p hp).1 (a p hp).2) mid
  exact ⟨b,m,z,_,⟨cc,fun p hp => ⟨h p hp,a p hp⟩⟩,mid,⟨_,hz,rfl⟩⟩

def TiltReaches (γ : Circle → ℂ) (ρ : ℂ → ℝ) (l : PairSpace → ℝ) (b : Bool) (m z : Circle) :=
  ∀ δ : ℝ, 0 < δ → ∃ (a v : Circle) (r : ℝ) (K : Set (Circle × Circle)), TiltPairs γ ρ l b K ∧
    (a,rot a (1/2)) ∈ K ∧ (v,rot v r) ∈ K ∧
    dist (a,v,rot v r) (m,z,z) < δ

theorem tilt_reach (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (cl : Continuous l)
    (s : SplitSlab γ) (o : OpenSlab ρ) :
    ∃ b m z, TiltReaches γ ρ l b m z := by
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
  choose b m z K hk using fun n => tilt_band c inj cr bd miss wrap cl s o (hh n) (hp n)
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

variable {b : Bool} {m z : Circle}
theorem TiltReaches.choose (h : TiltReaches γ ρ l b m z)
    {P : Circle × Circle × Circle → Prop} (p : ∀ᶠ x in 𝓝 (m,z,z), P x) :
    ∃ (a v : Circle) (r : ℝ) (K : Set (Circle × Circle)), TiltPairs γ ρ l b K ∧
    (a,rot a (1/2)) ∈ K ∧ (v,rot v r) ∈ K ∧ P (a,v,rot v r) := by
  obtain ⟨δ,dp,w⟩ := Metric.eventually_nhds_iff.mp p
  obtain ⟨a,v,r,K,ok,i,j,d⟩ := h δ dp
  exact ⟨a,v,r,K,ok,i,j,w d⟩

theorem TiltReaches.closed (h : TiltReaches γ ρ l b m z) {S : Set (Circle × Circle × Circle)}
    (cl : IsClosed S)
    (holds : ∀ (a v : Circle) (r : ℝ) (K : Set (Circle × Circle)), TiltPairs γ ρ l b K →
      (a,rot a (1/2)) ∈ K → (v,rot v r) ∈ K → (a,v,rot v r) ∈ S) :
    (m,z,z) ∈ S := by
  by_contra bad
  obtain ⟨a,v,r,K,ok,i,j,n⟩ := h.choose (cl.isOpen_compl.eventually_mem bad)
  exact n (holds a v r K ok i j)

theorem TiltReaches.end_value (h : TiltReaches γ ρ l b m z) : toward b z = 1 := by
  let S := {p : Circle × Circle × Circle |
    (0 ≤ across b p.2.1 ∧ across b p.2.2 ≤ 0) ∧
    (0 ≤ toward b p.2.1 ∨ 0 ≤ toward b p.2.2)}
  have l : Continuous (fun p : Circle × Circle × Circle => p.2.1) := continuous_fst.comp continuous_snd
  have r : Continuous (fun p : Circle × Circle × Circle => p.2.2) := continuous_snd.comp continuous_snd
  have cl : IsClosed S :=
    ((isClosed_le continuous_const ((across_c b).comp l)).inter
      (isClosed_le ((across_c b).comp r) continuous_const)).inter
      ((isClosed_le continuous_const ((toward_c b).comp l)).union
        (isClosed_le continuous_const ((toward_c b).comp r)))
  have ok : (m,z,z) ∈ S := by
    apply h.closed cl
    intro a v r K k _ j
    obtain ⟨d,_,e⟩ := k.2 _ j
    obtain ⟨x,y⟩ := along_order d
    exact ⟨⟨x.le,y.le⟩,forward_half d e⟩
  have az : across b z = 0 := le_antisymm ok.1.2 ok.1.1
  have tz : 0 ≤ toward b z := ok.2.elim id id
  have j : toward b z * toward b z + across b z * across b z = 1 := by
    cases b <;> simpa [toward,across] using unit_eq z
  rw [az] at j
  nlinarith

end SquarePeg.ArcReturn
