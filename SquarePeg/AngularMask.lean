import SquarePeg.BoxWinding

/-! Locality and finite additivity of the masked angular grid. These
facts do not depend on refinement invariance or an ordinary degree. -/

noncomputable section
namespace SquarePeg.AngularIndex
open Set Filter Real Metric Finset Grid DiagonalMeans
open scoped unitInterval Topology Classical

/-- A statement holding whenever four vertices share a sufficiently
small neighborhood holds on every fine grid cell. -/
private theorem fine_faces (P : Box → Box → Box → Box → Prop)
    (loc : ∀ x, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, P a b c d) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, i < n → j < n →
      P (node n i,node n j) (node n (i+1),node n j)
        (node n i,node n (j+1)) (node n (i+1),node n (j+1)) := by
  let cover := {U : Set Box | IsOpen U ∧
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, P a b c d}
  have full : (univ : Set Box) ⊆ ⋃₀ cover := by
    intro x _
    obtain ⟨S,hS,h⟩ := loc x
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hS
    exact mem_sUnion.mpr ⟨ball x r,⟨isOpen_ball,fun a ha b hb c hc d hd =>
      h a (sub ha) b (sub hb) c (sub hc) d (sub hd)⟩,mem_ball_self hr⟩
  obtain ⟨ε,hε,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)] with n hn h
  intro i j hi hj
  obtain ⟨U,u,sub⟩ := small (node n i,node n j) (mem_univ _)
  have si : dist (node n (i+1)) (node n i) < ε := by rw [node_step hn hi]; exact h
  have sj : dist (node n (j+1)) (node n j) < ε := by rw [node_step hn hj]; exact h
  have same (t : I) : dist t t < ε := by simp [hε]
  have near (a b : I) (p : dist a (node n i) < ε) (q : dist b (node n j) < ε) :
      (a,b) ∈ U := by
    apply sub
    change max (dist a (node n i)) (dist b (node n j)) < ε
    exact max_lt p q
  exact u.2 _ (sub (mem_ball_self hε))
    _ (near _ _ si (same _)) _ (near _ _ (same _) sj) _ (near _ _ si sj)

private theorem quiet {F : Box → ℂ} (cf : Continuous F) {x : Box} (e : F x ≠ 0) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      faceChange (F a) (F b) (F c) (F d) = 0 := by
  obtain ⟨ε,hε,q⟩ := delta_curl e
  exact ⟨F ⁻¹' ball (F x) ε,(isOpen_ball.preimage cf).mem_nhds (mem_ball_self hε),
    fun a ha b hb c hc d hd => q _ _ _ _ ha hb hc hd⟩

def weightedSlice (F : Box → ℂ) (w : Box → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n,
    w (node n i,node n j) * faceCurl (fun p => F p.2) n 0 i j

def maskWeight (h : Box → ℝ) (x : Box) : ℝ :=
  if h x < 0 then 1 else 0

def localFlux (F : Box → ℂ) (h : Box → ℝ) (n : ℕ) : ℝ :=
  weightedSlice F (maskWeight h) n

theorem localFlux_eq (F : Box → ℂ) (h : Box → ℝ) (n : ℕ) :
    localFlux F h n = maskedFaceFlux (fun p => F p.2) (fun p => h p.2) n 0 := rfl

/-- Only the values near actual zeros can affect the eventual
weighted grid, regardless of the behavior of weights elsewhere. -/
theorem weightedSlice_congr {F : Box → ℂ} (cf : Continuous F)
    {u v : Box → ℝ} (near : ∀ x, F x = 0 → ∀ᶠ y in 𝓝 x, u y = v y) :
    ∀ᶠ n : ℕ in atTop, weightedSlice F u n = weightedSlice F v n := by
  have fine := fine_faces (fun a b c d =>
    u a * faceChange (F a) (F b) (F c) (F d) =
      v a * faceChange (F a) (F b) (F c) (F d)) (by
    intro x
    by_cases e : F x = 0
    · refine ⟨{y | u y = v y},near x e,?_⟩
      intro a ha b _ c _ d _
      rw [show u a = v a from ha]
    obtain ⟨U,hU,q⟩ := quiet cf e
    refine ⟨U,hU,?_⟩
    intro a ha b hb c hc d hd
    simp [q a ha b hb c hc d hd])
  filter_upwards [fine] with n eq
  unfold weightedSlice
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact eq i j (mem_range.mp hi) (mem_range.mp hj)

theorem weightedSlice_add (F : Box → ℂ) (u v : Box → ℝ) (n : ℕ) :
    weightedSlice F (fun x => u x + v x) n = weightedSlice F u n + weightedSlice F v n := by
  simp only [weightedSlice,add_mul,sum_add_distrib]

theorem weightedSlice_scale (F : Box → ℂ) (u : Box → ℝ) (a : ℝ) (n : ℕ) :
    weightedSlice F (fun x => a * u x) n = a * weightedSlice F u n := by
  simp only [weightedSlice,mul_sum,mul_assoc]

theorem weightedSlice_zero (F : Box → ℂ) (n : ℕ) :
    weightedSlice F (fun _ => 0) n = 0 := by
  simp [weightedSlice]

theorem maskWeight_local {h : Box → ℝ} (ch : Continuous h) {x : Box}
    (hx : h x ≠ 0) : ∀ᶠ y in 𝓝 x, maskWeight h y = maskWeight h x := by
  rcases lt_or_gt_of_ne hx with neg | pos
  · filter_upwards [(isOpen_lt ch continuous_const).mem_nhds neg] with y hy
    simp [maskWeight,hy,neg]
  · filter_upwards [(isOpen_lt continuous_const ch).mem_nhds pos] with y hy
    simp [maskWeight,hy.asymm,pos.asymm]

/-- Two separators agreeing in sign on the exact zero locus give the
same grid eventually. No side-clearance assumption is needed. -/
theorem localFlux_congr {F : Box → ℂ} {h k : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h) (ck : Continuous k)
    (sh : ∀ x, F x = 0 → h x ≠ 0) (sk : ∀ x, F x = 0 → k x ≠ 0)
    (same : ∀ x, F x = 0 → (h x < 0 ↔ k x < 0)) :
    ∀ᶠ n : ℕ in atTop, localFlux F h n = localFlux F k n := by
  unfold localFlux
  apply weightedSlice_congr cf
  intro x e
  filter_upwards [maskWeight_local ch (sh x e),maskWeight_local ck (sk x e)] with y a b
  rw [a,b]
  exact if_congr (same x e) rfl rfl

theorem localFlux_zero {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h) (safe : ∀ x, F x = 0 → 0 < h x) :
    ∀ᶠ n : ℕ in atTop, localFlux F h n = 0 := by
  have eq := weightedSlice_congr cf (u := maskWeight h) (v := fun _ => 0) (by
    intro x e
    filter_upwards [maskWeight_local ch (safe x e).ne'] with y hy
    rw [hy]
    simp [maskWeight,(safe x e).asymm])
  filter_upwards [eq] with n en
  exact en.trans (weightedSlice_zero F n)

/-- Additivity for disjoint selected zeros, without any restriction
on mask overlap away from the exact zero space. -/
theorem localFlux_add {F : Box → ℂ} {h k l : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h) (ck : Continuous k) (cl : Continuous l)
    (sh : ∀ x, F x = 0 → h x ≠ 0) (sk : ∀ x, F x = 0 → k x ≠ 0)
    (sl : ∀ x, F x = 0 → l x ≠ 0)
    (union : ∀ x, F x = 0 → (h x < 0 ↔ k x < 0 ∨ l x < 0))
    (disj : ∀ x, F x = 0 → ¬ (k x < 0 ∧ l x < 0)) :
    ∀ᶠ n : ℕ in atTop, localFlux F h n = localFlux F k n + localFlux F l n := by
  have eq := weightedSlice_congr cf (u := maskWeight h)
      (v := fun x => maskWeight k x + maskWeight l x) (by
    intro x e
    have base : maskWeight h x = maskWeight k x + maskWeight l x := by
      by_cases kn : k x < 0
      · by_cases ln : l x < 0
        · exact (disj x e ⟨kn,ln⟩).elim
        · have hn := (union x e).mpr (Or.inl kn)
          simp [maskWeight,hn,kn,ln]
      · by_cases ln : l x < 0
        · have hn := (union x e).mpr (Or.inr ln)
          simp [maskWeight,hn,kn,ln]
        · have hn : ¬ h x < 0 := fun a => Or.elim ((union x e).mp a) kn ln
          simp [maskWeight,hn,kn,ln]
    filter_upwards [maskWeight_local ch (sh x e),maskWeight_local ck (sk x e),
      maskWeight_local cl (sl x e)] with y a b c
    change maskWeight h y = maskWeight k y + maskWeight l y
    rw [a,b,c]
    exact base)
  filter_upwards [eq] with n en
  exact en.trans (weightedSlice_add F (maskWeight k) (maskWeight l) n)

private theorem quiet_mask {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    {x : Box} (notSel : ¬ (F x = 0 ∧ h x < 0)) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      maskWeight h a * faceChange (F a) (F b) (F c) (F d) = 0 := by
  by_cases e : F x = 0
  · have p : 0 < h x := lt_of_le_of_ne
      (le_of_not_gt (fun hn => notSel ⟨e,hn⟩)) (Ne.symm (sep x e))
    refine ⟨{y | 0 < h y},(isOpen_lt continuous_const ch).mem_nhds p,?_⟩
    intro a ha b _ c _ d _
    have hp : 0 < h a := ha
    simp [maskWeight,hp.asymm]
  obtain ⟨U,hU,q⟩ := quiet cf e
  exact ⟨U,hU,fun a ha b hb c hc d hd => by simp [q a ha b hb c hc d hd]⟩

/-- The germ of a selected zero set suffices to compute its charge.
Residuals may differ arbitrarily near rejected zeros and on the
boundary; no global extension of a localized residual is needed. -/
theorem localFlux_germ_congr {F G : Box → ℂ} {h k : Box → ℝ}
    (cf : Continuous F) (cg : Continuous G) (ch : Continuous h) (ck : Continuous k)
    (sh : ∀ x, F x = 0 → h x ≠ 0) (sk : ∀ x, G x = 0 → k x ≠ 0)
    (same : ∀ x, (F x = 0 ∧ h x < 0) ↔ (G x = 0 ∧ k x < 0))
    (germ : ∀ x, F x = 0 ∧ h x < 0 → ∀ᶠ y in 𝓝 x, F y = G y) :
    ∀ᶠ n : ℕ in atTop, localFlux F h n = localFlux G k n := by
  have fine := fine_faces (fun a b c d =>
      maskWeight h a * faceChange (F a) (F b) (F c) (F d) =
        maskWeight k a * faceChange (G a) (G b) (G c) (G d)) (by
    intro x
    by_cases sel : F x = 0 ∧ h x < 0
    · have t := (same x).mp sel
      let U := {y : Box | F y = G y} ∩ ({y | h y < 0} ∩ {y | k y < 0})
      have hu : U ∈ 𝓝 x := inter_mem (germ x sel) (inter_mem
        ((isOpen_lt ch continuous_const).mem_nhds sel.2)
        ((isOpen_lt ck continuous_const).mem_nhds t.2))
      refine ⟨U,hu,?_⟩
      intro a ha b hb c hc d hd
      have hn : h a < 0 := ha.2.1
      have kn : k a < 0 := ha.2.2
      rw [show F a = G a from ha.1,show F b = G b from hb.1,
        show F c = G c from hc.1,show F d = G d from hd.1]
      simp [maskWeight,hn,kn]
    · obtain ⟨U,hU,q⟩ := quiet_mask cf ch sh sel
      obtain ⟨V,hV,r⟩ := quiet_mask cg ck sk (fun bad => sel ((same x).mpr bad))
      exact ⟨U ∩ V,inter_mem hU hV,fun a ha b hb c hc d hd =>
        (q a ha.1 b hb.1 c hc.1 d hd.1).trans (r a ha.2 b hb.2 c hc.2 d hd.2).symm⟩)
  filter_upwards [fine] with n eq
  unfold localFlux weightedSlice
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  exact eq i j (mem_range.mp hi) (mem_range.mp hj)

end SquarePeg.AngularIndex
end
