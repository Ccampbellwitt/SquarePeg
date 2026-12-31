import SquarePeg.AngularWeighted
import SquarePeg.AngularReadout
import SquarePeg.JointSlice

/-! The selected marked product on the actual planar zero locus.
Unlike the physical-side collar construction, the marker label lives
only over the exact base zeros. Rejected base and marker zeros may
meet walls. The signed marker-column grid stabilizes to the intrinsic
integer index of the actual fiber multiplicities. -/

noncomputable section
namespace SquarePeg.MarkedProduct
open Set Filter Real Metric Grid DiagonalMeans AngularIndex
  LocalDegree TurningSectors DiagonalFibers JointSlice
open scoped unitInterval Topology Classical

/-- Restrict the ambient scalar marker residual to the exact zero
space of the two real base equations. -/
def restrictMarker (F : Box → ℂ) (h : Box × I → ℝ)
    (p : BaseZero F × I) : ℝ := h (p.1.val,p.2)

theorem restrictMarker_cont (F : Box → ℂ) {h : Box × I → ℝ}
    (ch : Continuous h) : Continuous (restrictMarker F h) :=
  ch.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

structure MarkedSelection (F : Box → ℂ) (h : Box × I → ℝ) where
  roots : Set (Zeros (restrictMarker F h))
  clopen : IsClopen roots
  ends : ∀ z ∈ roots, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1
  inside : ∀ z ∈ roots, Inside z.val.1.val

namespace MarkedSelection

variable {F : Box → ℂ} {h : Box × I → ℝ} (S : MarkedSelection F h)

def fiberMass (ch : Continuous h) (z : BaseZero F) : ℤ :=
  DiagonalFibers.mass (restrictMarker_cont F ch) z S.roots

theorem fiberMass_cont (ch : Continuous h) : Continuous (S.fiberMass ch) := by
  apply (TurningSectors.marked_degree (restrictMarker_cont F ch) S.clopen S.ends).congr
  intro z
  exact (DiagonalFibers.mass_eq (restrictMarker_cont F ch) z S.clopen).symm

theorem fiberMass_clear (ch : Continuous h) (z : BaseZero F)
    (nz : S.fiberMass ch z ≠ 0) : Inside z.val := by
  by_contra no
  have empty : includeRoot (restrictMarker F h) z ⁻¹' S.roots = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    exact no (S.inside (includeRoot (restrictMarker F h) z t) ht)
  apply nz
  unfold fiberMass DiagonalFibers.mass
  rw [empty]
  exact Weight.empty _

/-- Continuous signed integer mass on the ACTUAL base zero space.
Only nonzero mass has to stay away from the base walls. -/
def multiplicity (ch : Continuous h) : AngularIndex.Multiplicity F :=
  ⟨S.fiberMass ch,S.fiberMass_cont ch,S.fiberMass_clear ch⟩

end MarkedSelection

/-- The original ambient coordinates of a marked joint zero. -/
def jointEmbed {F : Box → ℂ} {h : Box × I → ℝ}
    (z : Zeros (restrictMarker F h)) : Box × I := (z.val.1.val,z.val.2)

theorem jointEmbed_cont {F : Box → ℂ} {h : Box × I → ℝ} :
    Continuous (jointEmbed (F := F) (h := h)) :=
  (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

theorem jointEmbed_inj {F : Box → ℂ} {h : Box × I → ℝ} :
    Function.Injective (jointEmbed (F := F) (h := h)) := by
  intro x y e
  have b := congrArg (fun p : Box × I => p.1) e
  have t := congrArg (fun p : Box × I => p.2) e
  exact Subtype.ext (Prod.ext (Subtype.ext b) t)

/-- The restricted-base representation is homeomorphic to the
ambient triple-equation zero space. In particular clopen selections
and connectedness are preserved, not just their projected masses. -/
abbrev ActualJointZero (F : Box → ℂ) (h : Box × I → ℝ) :=
  {p : Box × I // F p.1=0 ∧ h p=0}

def actualJointHomeomorph (F : Box → ℂ) (h : Box × I → ℝ) :
    Zeros (restrictMarker F h) ≃ₜ ActualJointZero F h where
  toFun z := ⟨jointEmbed z,⟨z.val.1.property,z.property⟩⟩
  invFun p := ⟨(⟨p.val.1,p.property.1⟩,p.val.2),p.property.2⟩
  left_inv z := by rcases z with ⟨⟨⟨x,e⟩,t⟩,r⟩; rfl
  right_inv p := by rcases p with ⟨⟨x,t⟩,e,r⟩; rfl
  continuous_toFun := jointEmbed_cont.subtype_mk _
  continuous_invFun := by
    have c : Continuous (fun p : ActualJointZero F h =>
        (⟨p.val.1,p.property.1⟩ : BaseZero F)) :=
      (continuous_fst.comp continuous_subtype_val).subtype_mk _
    exact (c.prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _

/-- A genuine clopen selection of the ambient three-equation zeros
defines the same marked selection on the actual base zero space. -/
def MarkedSelection.ofActual {F : Box → ℂ} {h : Box × I → ℝ}
    (U : Set (ActualJointZero F h)) (cl : IsClopen U)
    (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (inside : ∀ z ∈ U, Inside z.val.1) : MarkedSelection F h :=
  ⟨actualJointHomeomorph F h ⁻¹' U,cl.preimage (actualJointHomeomorph F h).continuous,
    fun z hz => ends (actualJointHomeomorph F h z) hz,
    fun z hz => inside (actualJointHomeomorph F h z) hz⟩

structure Gate {F : Box → ℂ} {h : Box × I → ℝ} (S : MarkedSelection F h) where
  b : Box × I → ℝ
  cb : Continuous b
  pos : ∀ z ∈ S.roots, 0 < b (jointEmbed z)
  neg : ∀ z ∉ S.roots, b (jointEmbed z) < 0

/-- Isolate the chosen actual joint zeros by an ambient continuous
gate, with no requirement on signs away from the exact joint zeros. -/
theorem exists_gate {F : Box → ℂ} (cf : Continuous F)
    {h : Box × I → ℝ} (ch : Continuous h) (S : MarkedSelection F h) :
    Nonempty (Gate S) := by
  haveI : CompactSpace (BaseZero F) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cf continuous_const).isCompact
  haveI : CompactSpace (Zeros (restrictMarker F h)) :=
    isCompact_iff_compactSpace.mp
      (isClosed_eq (restrictMarker_cont F ch) continuous_const).isCompact
  have a := (S.clopen.compl.isClosed.isCompact.image
    (jointEmbed_cont (F := F) (h := h))).isClosed
  have b := (S.clopen.isClosed.isCompact.image
    (jointEmbed_cont (F := F) (h := h))).isClosed
  have d : Disjoint (jointEmbed '' S.rootsᶜ) (jointEmbed '' S.roots) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hx ((jointEmbed_inj e) ▸ hy)
  obtain ⟨u,z,o,_⟩ := exists_continuous_zero_one_of_isClosed a b d
  refine ⟨⟨fun x => 2*u x-1,(continuous_const.mul u.continuous).sub continuous_const,?_,?_⟩⟩
  · intro x hx
    change 0 < 2*u (jointEmbed x)-1
    rw [o (mem_image_of_mem _ hx)]
    norm_num
  · intro x hx
    change 2*u (jointEmbed x)-1 < 0
    rw [z (mem_image_of_mem _ (show x ∈ S.rootsᶜ from hx))]
    norm_num

/-- An off-base sample column computes the actual signed fiber mass
at every sufficiently nearby sufficiently fine planar sample. -/
theorem gate_column {F : Box → ℂ} {h : Box × I → ℝ} (ch : Continuous h)
    (S : MarkedSelection F h) (B : Gate S) (z : BaseZero F) :
    ∃ ε > (0:ℝ), ∀ x : Box, dist x z.val < ε → ∀ n : ℕ, 0 < n →
      1/(n:ℝ) < ε → column h B.b x n = S.fiberMass ch z := by
  let H := restrictMarker F h
  have cH : Continuous H := restrictMarker_cont F ch
  let T := test cH (one_cont H) (fiber_cont z)
  let V := includeRoot H z ⁻¹' S.roots
  have v : IsClopen V := S.clopen.preimage (include_cont z)
  let P := T.piece V v
  have eq : S.fiberMass ch z = P.index 0 1 :=
    T.evaluate v P (T.prescribed V v)
  rw [eq]
  apply column_near ch B.cb z.val P
  · intro t e
    let x : Zeros H := ⟨(z,t),e⟩
    by_cases hx : x ∈ S.roots
    · exact (B.pos x hx).ne'
    exact (B.neg x hx).ne
  · intro t e
    let r : Zeros (H ∘ fiber z) := ⟨t,e⟩
    have j : P.jump ⟨t,e⟩ = V.indicator T.j r := T.prescribed V v r
    rw [j]
    by_cases m : r ∈ V
    · have sign : 0 < B.b (z.val,t) := B.pos (includeRoot H z r) m
      rw [indicator_of_mem m,bit,if_neg (not_le.mpr sign)] <;> rfl
    have sign : B.b (z.val,t) < 0 := B.neg (includeRoot H z r) m
    rw [indicator_of_notMem m,bit,if_pos sign.le]
  · intro t atEnd e
    let x : Zeros H := ⟨(z,t),e⟩
    exact B.neg x (fun m => atEnd.elim (S.ends x m).1 (S.ends x m).2)

private def Good (P : ℕ → Box → Box → Box → Box → Prop) (U : Set Box) :=
  ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, ∀ n : ℕ, 0 < n →
    dist b a = 1/(n:ℝ) → P n a b c d

private theorem fine_marker_faces (P : ℕ → Box → Box → Box → Box → Prop)
    (localP : ∀ x, ∃ U ∈ 𝓝 x, Good P U) :
    ∀ᶠ n : ℕ in atTop, ∀ i j, i < n → j < n →
      P n (node n i,node n j) (node n (i+1),node n j)
        (node n i,node n (j+1)) (node n (i+1),node n (j+1)) := by
  let cover := {U : Set Box | IsOpen U ∧ Good P U}
  have full : (univ : Set Box) ⊆ ⋃₀ cover := by
    intro x _
    obtain ⟨S,hS,h⟩ := localP x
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
  have step : dist (node n (i+1),node n j) (node n i,node n j) = 1/(n:ℝ) := by
    change max (dist (node n (i+1)) (node n i)) (dist (node n j) (node n j)) = _
    rw [dist_self,max_eq_left dist_nonneg,node_step hn hi]
  have near (a b : I) (p : dist a (node n i) < ε) (q : dist b (node n j) < ε) :
      (a,b) ∈ U := by
    apply sub
    change max (dist a (node n i)) (dist b (node n j)) < ε
    exact max_lt p q
  exact u.2 _ (sub (mem_ball_self hε))
    _ (near _ _ si (same _)) _ (near _ _ (same _) sj) _ (near _ _ si sj) n hn step

/-- Mesh-dependent weights, e.g. marker columns, may replace a fixed
weight provided they coincide locally at every actual base zero on
all sufficiently fine meshes. Nonzero cells away from actual zeros
vanish by the quiet-curl lemma. -/
theorem weightedSlice_sample_congr {F : Box → ℂ} (cf : Continuous F)
    (a : ℕ → Box → ℝ) (w : Box → ℝ)
    (near : ∀ x, F x=0 → ∃ ε > (0:ℝ), ∀ y, dist y x<ε →
      ∀ n : ℕ, 0<n → 1/(n:ℝ)<ε → a n y=w y) :
    ∀ᶠ n : ℕ in atTop, weightedSlice F (a n) n = weightedSlice F w n := by
  have f := fine_marker_faces (fun n x y z v =>
      a n x * faceChange (F x) (F y) (F z) (F v) =
      w x * faceChange (F x) (F y) (F z) (F v)) (by
    intro x
    by_cases e : F x=0
    · obtain ⟨ε,hε,agree⟩ := near x e
      refine ⟨ball x (ε/2),ball_mem_nhds _ (half_pos hε),?_⟩
      intro p hp q hq r _ s _ n hn step
      have l := mem_ball.mp hp
      have u := mem_ball.mp hq
      have sm : 1/(n:ℝ)<ε := by
        rw [←step]
        linarith [dist_triangle_right q p x]
      rw [agree p (by linarith) n hn sm]
    obtain ⟨ε,hε,quiet⟩ := delta_curl e
    refine ⟨F ⁻¹' ball (F x) ε,(isOpen_ball.preimage cf).mem_nhds (mem_ball_self hε),?_⟩
    intro p hp q hq r hr s hs _ _ _
    have z : faceChange (F p) (F q) (F r) (F s) = 0 :=
      quiet _ _ _ _ hp hq hr hs
    simp only [z,mul_zero])
  filter_upwards [f] with n eq
  unfold weightedSlice
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj =>
    eq i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

/-- The triangular joint grid is made from the original base residual,
the marker residual and an ambient selector, without precomputed
fiber multiplicities in its definition. -/
def markedSample (F : Box → ℂ) (h b : Box × I → ℝ) (n : ℕ) : ℝ :=
  weightedSlice F (fun x => (column h b x n:ℝ)) n / (2*π)

/-- The actual selected marked triangular joint index is the intrinsic
weighted angular index of the true signed fiber masses. The finite-set
support and the planar masks used in the proof are auxiliary choices. -/
theorem marked_product {F : Box → ℂ} (cf : Continuous F)
    {h : Box × I → ℝ} (ch : Continuous h)
    (S : MarkedSelection F h) (B : Gate S) :
    ∀ᶠ n : ℕ in atTop, markedSample F h B.b n =
      ((S.multiplicity ch).index cf:ℝ) := by
  let M := S.multiplicity ch
  let s := M.support cf
  have hs : M.IsSupport s := M.support_spec cf
  let D (k : ℤ) : AngularIndex.Mask {z : BaseZero F | M.m z = k} :=
    Classical.choice (exists_mask cf ((isClopen_discrete ({k} : Set ℤ)).preimage M.cont))
  let w (x : Box) := ∑ k ∈ s, (k:ℝ)*maskWeight (D k).h x
  have wzero (z : BaseZero F) : w z.val = (M.m z:ℝ) := by
    have ev (k : ℤ) : (k:ℝ)*maskWeight (D k).h z.val =
        if M.m z=k then (k:ℝ) else 0 := by
      have nn : (D k).h z.val<0 ↔ M.m z=k := (D k).negative z
      by_cases e : M.m z=k
      · rw [maskWeight,if_pos (nn.mpr e),if_pos e,mul_one]
      · rw [maskWeight,if_neg (fun h => e (nn.mp h)),if_neg e,mul_zero]
    unfold w
    rw [show (∑ k ∈ s, (k:ℝ)*maskWeight (D k).h z.val) =
      ∑ k ∈ s, if M.m z=k then (k:ℝ) else 0 from Finset.sum_congr rfl fun k _ => ev k]
    by_cases zero : M.m z=0
    · rw [zero,Int.cast_zero]
      apply Finset.sum_eq_zero
      intro k hk
      have nk : k≠0 := fun e => hs.1 (e ▸ hk)
      exact if_neg (Ne.symm nk)
    have hmem : M.m z ∈ s := hs.2 z zero
    have e := Finset.sum_eq_single_of_mem (M.m z) hmem
      (fun j _ ne => show (if M.m z=j then (j:ℝ) else 0)=0 from if_neg (Ne.symm ne))
    simpa using e
  have wloc (z : BaseZero F) : ∀ᶠ y in 𝓝 z.val, w y = (M.m z:ℝ) := by
    have all : ∀ᶠ y in 𝓝 z.val, ∀ k ∈ s,
        maskWeight (D k).h y = maskWeight (D k).h z.val := by
      apply (eventually_all_finset _).mpr
      intro k _
      exact maskWeight_local (D k).cont ((D k).separated z)
    filter_upwards [all] with y eq
    have a : w y = w z.val := by
      unfold w
      exact Finset.sum_congr rfl fun k hk => by rw [eq k hk]
    exact a.trans (wzero z)
  have close (x : Box) (e : F x=0) :
      ∃ ε > (0:ℝ), ∀ y, dist y x<ε → ∀ n : ℕ, 0<n → 1/(n:ℝ)<ε →
        (column h B.b y n:ℝ)=w y := by
    let z : BaseZero F := ⟨x,e⟩
    obtain ⟨δ,hd,col⟩ := gate_column ch S B z
    obtain ⟨ρ,hρ,sub⟩ := Metric.mem_nhds_iff.mp (wloc z)
    refine ⟨min δ ρ,lt_min hd hρ,?_⟩
    intro y hy n hn sm
    have a := col y (lt_min_iff.mp hy).1 n hn (lt_min_iff.mp sm).1
    have b : w y = (M.m z:ℝ) := sub (mem_ball.mpr (lt_min_iff.mp hy).2)
    rw [a,b] <;> rfl
  have eq := weightedSlice_sample_congr cf (fun n x => (column h B.b x n:ℝ)) w close
  have read := M.index_read cf hs (fun k => (D k).h) (fun k => (D k).cont)
    (fun k z => by
      by_cases e : M.m z=k
      · rw [if_pos e]
        exact ((D k).sign z).trans (if_pos (show z ∈ {z : BaseZero F | M.m z=k} from e))
      · rw [if_neg e]
        exact ((D k).sign z).trans (if_neg (show z ∉ {z : BaseZero F | M.m z=k} from e)))
  filter_upwards [eq,read] with n a b
  unfold markedSample
  rw [a]
  have sumb : weightedSlice F w n = ∑ k ∈ s, (k:ℝ)*localFlux F (D k).h n :=
    weightedSlice_sum_scale F s (fun k => (k:ℝ)) (fun k => maskWeight (D k).h) n
  rw [sumb,b]
  exact mul_div_cancel_left₀ _ two_pi_pos.ne'

/-- The same actual clopen marked zero family has the same eventual
integer for every choice of ambient isolating gate. -/
theorem marked_gate_independent {F : Box → ℂ} (cf : Continuous F)
    {h : Box × I → ℝ} (ch : Continuous h) (S : MarkedSelection F h)
    (B C : Gate S) :
    ∀ᶠ n : ℕ in atTop, markedSample F h B.b n = markedSample F h C.b n := by
  filter_upwards [marked_product cf ch S B,marked_product cf ch S C] with n a b
  exact a.trans b.symm

end SquarePeg.MarkedProduct
end
