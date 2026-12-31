import SquarePeg.AngularWeighted

/-! A discrete current intersection with an arbitrary scalar cut of a
complex zero family. This is a signed sum over all three directions,
not a graph of the cut over a horizontal parameter. -/

noncomputable section
namespace SquarePeg.ObliqueCut
open Grid Real Finset Filter
open scoped unitInterval Topology Classical

def mulArray (Q A : Grid.Array) : Grid.Array := fun i j k => Q i j k * A i j k

/-- Product-rule crossing term from the forward faces of a cell.
It is signed, so folds of the scalar cut need not be removed. -/
def crossing (Q A B C : Grid.Array) (i j k : ℕ) : ℝ :=
  d₁ Q i j k * A (i+1) j k +
  d₂ Q i j k * B i (j+1) k +
  d₃ Q i j k * C i j (k+1)

def cutFlux (N : ℕ) (Q A B C : Grid.Array) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, crossing Q A B C i j k

theorem product_rule (Q A B C : Grid.Array) (i j k : ℕ) :
    d₁ (mulArray Q A) i j k + d₂ (mulArray Q B) i j k + d₃ (mulArray Q C) i j k =
      Q i j k * (d₁ A i j k + d₂ B i j k + d₃ C i j k) + crossing Q A B C i j k := by
  simp [d₁,d₂,d₃,mulArray,crossing] <;> ring

private theorem cube_sum_d₁ (N : ℕ) (D : Grid.Array) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, d₁ D i j k) =
      ∑ j ∈ range N, ∑ k ∈ range N, (D N j k-D 0 j k) := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_range_sub (fun i => D i j k) N

private theorem cube_sum_d₂ (N : ℕ) (D : Grid.Array) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, d₂ D i j k) =
      ∑ i ∈ range N, ∑ k ∈ range N, (D i N k-D i 0 k) := by
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_range_sub (fun j => D i j k) N

private theorem cube_sum_d₃ (N : ℕ) (D : Grid.Array) :
    (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, d₃ D i j k) =
      ∑ i ∈ range N, ∑ j ∈ range N, (D i j N-D i j 0) :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_range_sub (D i j) N

/-- On any finite cubical grid, an arbitrary scalar mask intersects a
divergence-free current in its top charge, if the four lateral
fluxes vanish and the cut admits the top but not the bottom current.
No monotonicity or topology of the scalar mask is required. -/
theorem cutFlux_eq_top (N : ℕ) (Q A B C : Grid.Array)
    (div : ∀ i j k, i<N → j<N → k<N →
      d₁ A i j k + d₂ B i j k + d₃ C i j k=0)
    (b₀ : ∀ i k, i<N → k<N → B i 0 k=0)
    (bN : ∀ i k, i<N → k<N → B i N k=0)
    (c₀ : ∀ i j, i<N → j<N → C i j 0=0)
    (cN : ∀ i j, i<N → j<N → C i j N=0)
    (low : ∀ j k, j<N → k<N → Q 0 j k * A 0 j k=0)
    (high : ∀ j k, j<N → k<N → Q N j k * A N j k=A N j k) :
    cutFlux N Q A B C = ∑ j ∈ range N, ∑ k ∈ range N, A N j k := by
  have fa : (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, d₁ (mulArray Q A) i j k) =
      ∑ j ∈ range N, ∑ k ∈ range N, A N j k := by
    rw [cube_sum_d₁]
    refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
    unfold mulArray
    rw [high j k (mem_range.mp hj) (mem_range.mp hk),
      low j k (mem_range.mp hj) (mem_range.mp hk),sub_zero]
  have fb : (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, d₂ (mulArray Q B) i j k)=0 := by
    rw [cube_sum_d₂]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro k hk
    simp [mulArray,b₀ i k (mem_range.mp hi) (mem_range.mp hk),
      bN i k (mem_range.mp hi) (mem_range.mp hk)]
  have fc : (∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N, d₃ (mulArray Q C) i j k)=0 := by
    rw [cube_sum_d₃]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    simp [mulArray,c₀ i j (mem_range.mp hi) (mem_range.mp hj),
      cN i j (mem_range.mp hi) (mem_range.mp hj)]
  calc
    cutFlux N Q A B C =
        ∑ i ∈ range N, ∑ j ∈ range N, ∑ k ∈ range N,
        (d₁ (mulArray Q A) i j k + d₂ (mulArray Q B) i j k + d₃ (mulArray Q C) i j k) := by
      unfold cutFlux
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
      rw [product_rule,div i j k (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk),
        mul_zero,zero_add]
    _ = _ := by simp only [sum_add_distrib,fa,fb,fc,add_zero]

/-- The original local sign-mask hypotheses make the selected curl
current divergence free, before any choice of scalar cut. -/
theorem masked_current_div {N : ℕ} (P u v w : Grid.Array)
    (h₁ : ∀ i j k, i<N → j<N → k<N → curl₁ u v w (i+1) j k≠0 →
      P (i+1) j k=P i j k)
    (h₂ : ∀ i j k, i<N → j<N → k<N → curl₂ u v w i (j+1) k≠0 →
      P i (j+1) k=P i j k)
    (h₃ : ∀ i j k, i<N → j<N → k<N → curl₃ u v w i j (k+1)≠0 →
      P i j (k+1)=P i j k) :
    ∀ i j k, i<N → j<N → k<N →
      d₁ (mulArray P (curl₁ u v w)) i j k +
      d₂ (mulArray P (curl₂ u v w)) i j k +
      d₃ (mulArray P (curl₃ u v w)) i j k=0 := by
  intro i j k hi hj hk
  have prod {p q x : ℝ} (h : x≠0 → p=q) : p*x=q*x := by
    by_cases hx : x=0
    · simp [hx]
    · rw [h hx]
  unfold d₁ d₂ d₃ mulArray
  rw [prod (h₁ i j k hi hj hk),prod (h₂ i j k hi hj hk),prod (h₃ i j k hi hj hk)]
  have h := congrArg (P i j k * ·) (div_curl u v w i j k)
  simpa only [d₁,d₂,d₃,mul_add,mul_sub,mul_zero] using h

/-- The angular current uses the same three oriented forward edges
and mask convention as maskedFaceFlux. -/
def edges₁ (G : Cube → ℂ) (n : ℕ) : Grid.Array :=
  fun i j k => delta (G (point n i j k)) (G (point n (i+1) j k))
def edges₂ (G : Cube → ℂ) (n : ℕ) : Grid.Array :=
  fun i j k => delta (G (point n i j k)) (G (point n i (j+1) k))
def edges₃ (G : Cube → ℂ) (n : ℕ) : Grid.Array :=
  fun i j k => delta (G (point n i j k)) (G (point n i j (k+1)))

def maskArray (h : Cube → ℝ) (n : ℕ) : Grid.Array :=
  fun i j k => if h (point n i j k)<0 then 1 else 0

def cutArray (g : Cube → ℝ) (n : ℕ) : Grid.Array :=
  fun i j k => if 0<g (point n i j k) then 1 else 0

/-- Intrinsic cubical intersection of the selected angular current
with the positive side of an arbitrary scalar residual g.
The definition has no frozen horizontal slice or supplied charge. -/
def scalarCutFlux (G : Cube → ℂ) (h g : Cube → ℝ) (n : ℕ) : ℝ :=
  let u := edges₁ G n
  let v := edges₂ G n
  let w := edges₃ G n
  let P := maskArray h n
  cutFlux n (cutArray g n) (mulArray P (curl₁ u v w))
    (mulArray P (curl₂ u v w)) (mulArray P (curl₃ u v w))

section Local
open Set Metric

/-- Uniform selected-cell mask and strict scalar-end signs. Other
zeros, including side zeros, do not enter this uniform condition. -/
private theorem uniform_cut_mask {G : Cube → ℂ} {h g : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h) (cs : Continuous g)
    (clear : ∀ x, G x=0 → h x<0 → DiagonalMeans.Inside x.2)
    (sep : ∀ x, G x=0 → h x≠0)
    (low : ∀ x, G x=0 → h x<0 → x.1=0 → g x<0)
    (high : ∀ x, G x=0 → h x<0 → x.1=1 → 0<g x) :
    ∃ δ > (0:ℝ), ∀ a b c d : Cube,
      dist b a<δ → dist c a<δ → dist d a<δ →
      faceChange (G a) (G b) (G c) (G d)≠0 →
      (∀ y, dist y a<δ → (h y<0 ↔ h a<0)) ∧
      (h a<0 → DiagonalMeans.Inside a.2 ∧
        (a.1=0 → g a<0) ∧ (a.1=1 → 0<g a)) := by
  have op : IsOpen {x : Cube | DiagonalMeans.Inside x.2} :=
    ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
        ((isOpen_ne.preimage (continuous_snd.comp continuous_snd)).inter
          (isOpen_ne.preimage (continuous_snd.comp continuous_snd)))))
  have o₀ : IsOpen {x : Cube | x.1≠0 ∨ g x<0} :=
    (isOpen_ne.preimage continuous_fst).union (isOpen_lt cs continuous_const)
  have o₁ : IsOpen {x : Cube | x.1≠1 ∨ 0<g x} :=
    (isOpen_ne.preimage continuous_fst).union (isOpen_lt continuous_const cs)
  let goodSel (x : Cube) : Prop := DiagonalMeans.Inside x.2 ∧ h x<0 ∧
    (x.1≠0 ∨ g x<0) ∧ (x.1≠1 ∨ 0<g x)
  have os : IsOpen {x : Cube | goodSel x} :=
    op.inter ((isOpen_lt ch continuous_const).inter (o₀.inter o₁))
  let good (U : Set Cube) : Prop :=
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, faceChange (G a) (G b) (G c) (G d)=0) ∨
    (∀ x ∈ U, goodSel x) ∨ (∀ x ∈ U, 0<h x)
  let cover := {U : Set Cube | IsOpen U ∧ good U}
  have full : (univ : Set Cube) ⊆ ⋃₀ cover := by
    intro x _
    by_cases e : G x=0
    · rcases lt_or_gt_of_ne (sep x e) with neg | pos
      · have l : x.1≠0 ∨ g x<0 := by
          by_cases a : x.1=0
          · exact Or.inr (low x e neg a)
          exact Or.inl a
        have r : x.1≠1 ∨ 0<g x := by
          by_cases a : x.1=1
          · exact Or.inr (high x e neg a)
          exact Or.inl a
        exact mem_sUnion.mpr ⟨{y | goodSel y},
          ⟨os,Or.inr (Or.inl fun _ hy => hy)⟩,clear x e neg,neg,l,r⟩
      exact mem_sUnion.mpr ⟨{y | 0<h y},
        ⟨isOpen_lt continuous_const ch,Or.inr (Or.inr fun _ hy => hy)⟩,pos⟩
    obtain ⟨r,hr,q⟩ := delta_curl e
    exact mem_sUnion.mpr ⟨G ⁻¹' ball (G x) r,⟨isOpen_ball.preimage cg,Or.inl
      (fun a ha b hb c hc d hd => q _ _ _ _ ha hb hc hd)⟩,mem_ball_self hr⟩
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  refine ⟨δ,hδ,?_⟩
  intro a b c d hb hc hd ne
  obtain ⟨U,hU,sub⟩ := small a (mem_univ a)
  have ha := sub (mem_ball_self hδ)
  rcases hU.2 with curl | neg | pos
  · exact (ne (curl a ha b (sub hb) c (sub hc) d (sub hd))).elim
  · have s := neg a ha
    refine ⟨fun y hy => iff_of_true (neg y (sub hy)).2.1 s.2.1,fun _ => ?_⟩
    exact ⟨s.1,fun e => s.2.2.1.resolve_left (fun no => no e),
      fun e => s.2.2.2.resolve_left (fun no => no e)⟩
  · have p := pos a ha
    exact ⟨fun y hy => iff_of_false (pos y (sub hy)).asymm p.asymm,
      fun ng => (p.asymm ng).elim⟩

end Local

/-- The selected physical scalar cut transports exactly the endpoint
angular charge. No monotonicity, smoothness, or unique physical-size
parameter is assumed. The cut may have nonisolated zeros. -/
theorem scalarCutFlux_from_ends {G : Cube → ℂ} {h g : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h) (cs : Continuous g)
    (clear : ∀ x, G x=0 → h x<0 → DiagonalMeans.Inside x.2)
    (sep : ∀ x, G x=0 → h x≠0)
    (low : ∀ x, G x=0 → h x<0 → x.1=0 → g x<0)
    (high : ∀ x, G x=0 → h x<0 → x.1=1 → 0<g x) :
    ∀ᶠ n : ℕ in atTop, scalarCutFlux G h g n = maskedFaceFlux G h n 1 := by
  obtain ⟨δ,hδ,gate⟩ := uniform_cut_mask cg ch cs clear sep low high
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hs
  have same (s : I) : dist s s < δ := by simp [hδ]
  have fwd {i : ℕ} (hi : i<n) : dist (node n (i+1)) (node n i)<δ := by
    rw [node_step hn hi]
    exact hs
  have back {i : ℕ} (hi : i<n) : dist (node n i) (node n (i+1))<δ := by
    rw [dist_comm]
    exact fwd hi
  let check₁ := fun (t : I) (j k : ℕ) (hj : j<n) (hk : k<n) =>
    gate (t,node n j,node n k) (t,node n (j+1),node n k)
      (t,node n j,node n (k+1)) (t,node n (j+1),node n (k+1))
      (max_lt (same t) (max_lt (fwd hj) (same (node n k))))
      (max_lt (same t) (max_lt (same (node n j)) (fwd hk)))
      (max_lt (same t) (max_lt (fwd hj) (fwd hk)))
  let check₂ := fun (i j k : ℕ) (hi : i<n) (hk : k<n) =>
    gate (point n i j k) (point n i j (k+1))
      (point n (i+1) j k) (point n (i+1) j (k+1))
      (max_lt (same (node n i)) (max_lt (same (node n j)) (fwd hk)))
      (max_lt (fwd hi) (max_lt (same (node n j)) (same (node n k))))
      (max_lt (fwd hi) (max_lt (same (node n j)) (fwd hk)))
  let check₃ := fun (i j k : ℕ) (hi : i<n) (hj : j<n) =>
    gate (point n i j k) (point n (i+1) j k)
      (point n i (j+1) k) (point n (i+1) (j+1) k)
      (max_lt (fwd hi) (max_lt (same (node n j)) (same (node n k))))
      (max_lt (same (node n i)) (max_lt (fwd hj) (same (node n k))))
      (max_lt (fwd hi) (max_lt (fwd hj) (same (node n k))))
  let u := edges₁ G n
  let v := edges₂ G n
  let w := edges₃ G n
  let P := maskArray h n
  let Q := cutArray g n
  let A := mulArray P (curl₁ u v w)
  let B := mulArray P (curl₂ u v w)
  let C := mulArray P (curl₃ u v w)
  have div : ∀ i j k, i<n → j<n → k<n → d₁ A i j k+d₂ B i j k+d₃ C i j k=0 :=
    masked_current_div P u v w
      (fun i j k hi hj hk hc => by
        have hg := check₁ (node n (i+1)) j k hj hk hc
        have he := hg.1 (point n i j k)
          (max_lt (back hi) (max_lt (same (node n j)) (same (node n k))))
        exact if_congr he.symm rfl rfl)
      (fun i j k hi hj hk hc => by
        have hg := check₂ i (j+1) k hi hk hc
        have he := hg.1 (point n i j k)
          (max_lt (same (node n i)) (max_lt (back hj) (same (node n k))))
        exact if_congr he.symm rfl rfl)
      (fun i j k hi hj hk hc => by
        have hg := check₃ i j (k+1) hi hj hc
        have he := hg.1 (point n i j k)
          (max_lt (same (node n i)) (max_lt (same (node n j)) (back hk)))
        exact if_congr he.symm rfl rfl)
  have b₀ (i k : ℕ) (hi : i<n) (hk : k<n) : B i 0 k=0 := by
    by_cases neg : h (point n i 0 k)<0
    · have e : curl₂ u v w i 0 k=0 := by
        by_contra hc
        exact ((check₂ i 0 k hi hk hc).2 neg).1.1 (node_zero n)
      simp [B,mulArray,P,maskArray,e]
    simp [B,mulArray,P,maskArray,neg]
  have bN (i k : ℕ) (hi : i<n) (hk : k<n) : B i n k=0 := by
    by_cases neg : h (point n i n k)<0
    · have e : curl₂ u v w i n k=0 := by
        by_contra hc
        exact ((check₂ i n k hi hk hc).2 neg).1.2.1 (node_last hn)
      simp [B,mulArray,P,maskArray,e]
    simp [B,mulArray,P,maskArray,neg]
  have c₀ (i j : ℕ) (hi : i<n) (hj : j<n) : C i j 0=0 := by
    by_cases neg : h (point n i j 0)<0
    · have e : curl₃ u v w i j 0=0 := by
        by_contra hc
        exact ((check₃ i j 0 hi hj hc).2 neg).1.2.2.1 (node_zero n)
      simp [C,mulArray,P,maskArray,e]
    simp [C,mulArray,P,maskArray,neg]
  have cN (i j : ℕ) (hi : i<n) (hj : j<n) : C i j n=0 := by
    by_cases neg : h (point n i j n)<0
    · have e : curl₃ u v w i j n=0 := by
        by_contra hc
        exact ((check₃ i j n hi hj hc).2 neg).1.2.2.2 (node_last hn)
      simp [C,mulArray,P,maskArray,e]
    simp [C,mulArray,P,maskArray,neg]
  have bot (j k : ℕ) (hj : j<n) (hk : k<n) : Q 0 j k * A 0 j k=0 := by
    by_cases neg : h (point n 0 j k)<0
    · by_cases hc : curl₁ u v w 0 j k=0
      · simp [A,mulArray,P,maskArray,hc]
      have gneg : g (point n 0 j k)<0 :=
        ((check₁ (node n 0) j k hj hk hc).2 neg).2.1 (node_zero n)
      have q : Q 0 j k=0 := if_neg gneg.asymm
      rw [q,zero_mul]
    simp [A,mulArray,P,maskArray,neg]
  have top (j k : ℕ) (hj : j<n) (hk : k<n) : Q n j k * A n j k=A n j k := by
    by_cases neg : h (point n n j k)<0
    · by_cases hc : curl₁ u v w n j k=0
      · simp [A,mulArray,P,maskArray,hc]
      have gpos : 0<g (point n n j k) :=
        ((check₁ (node n n) j k hj hk hc).2 neg).2.2 (node_last hn)
      have q : Q n j k=1 := if_pos gpos
      rw [q,one_mul]
    simp [A,mulArray,P,maskArray,neg]
  have e := cutFlux_eq_top n Q A B C div b₀ bN c₀ cN bot top
  change scalarCutFlux G h g n = maskedFaceFlux G h n (node n n) at e
  simpa only [node_last hn] using e

/-- Sum the original cut intersections of the nonzero integer layers. -/
def integerScalarCutFlux (G : Cube → ℂ) (g : Cube → ℝ) (s : Finset ℤ)
    (h : ℤ → Cube → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ s, (k:ℝ)*scalarCutFlux G (h k) g n

theorem integerScalarCutFlux_from_ends {G : Cube → ℂ} {g : Cube → ℝ}
    (cg : Continuous G) (cs : Continuous g) {m : MovingZero G → ℤ}
    (s : Finset ℤ) (nz : 0∉s) (h : ℤ → Cube → ℝ)
    (ch : ∀ k, Continuous (h k))
    (sign : ∀ k (z : MovingZero G), h k z.val = if m z=k then -1 else 1)
    (clear : ∀ z, m z≠0 → DiagonalMeans.Inside z.val.2)
    (low : ∀ z, m z≠0 → z.val.1=0 → g z.val<0)
    (high : ∀ z, m z≠0 → z.val.1=1 → 0<g z.val) :
    ∀ᶠ n : ℕ in atTop, integerScalarCutFlux G g s h n = integerFaceFlux G s h n 1 := by
  have each : ∀ᶠ n : ℕ in atTop, ∀ k ∈ s,
      scalarCutFlux G (h k) g n = maskedFaceFlux G (h k) n 1 := by
    apply (eventually_all_finset _).mpr
    intro k hk
    have nk : k≠0 := fun e => nz (e ▸ hk)
    have label (p : Cube) (e : G p=0) (neg : h k p<0) :
        m ⟨p,e⟩=k := by
      by_contra no
      have a := (sign k ⟨p,e⟩).trans (if_neg no)
      change h k p=1 at a
      linarith
    have active (p : Cube) (e : G p=0) (neg : h k p<0) :
        m ⟨p,e⟩≠0 := fun e' => nk ((label p e neg).symm.trans e')
    have sep (p : Cube) (e : G p=0) : h k p≠0 := by
      have a := sign k ⟨p,e⟩
      change h k p = _ at a
      rw [a]
      split <;> norm_num
    exact scalarCutFlux_from_ends cg (ch k) cs
      (fun p e ng => clear ⟨p,e⟩ (active p e ng)) sep
      (fun p e ng atEnd => low ⟨p,e⟩ (active p e ng) atEnd)
      (fun p e ng atEnd => high ⟨p,e⟩ (active p e ng) atEnd)
  filter_upwards [each] with n eq
  unfold integerScalarCutFlux integerFaceFlux
  exact sum_congr rfl fun k hk => by rw [eq k hk]

open AngularIndex

/-- The cut intersects a continuous integer multiplicity on the
actual moving zero space in the original intrinsic planar index.
For the physical-side equation, g is the side minus the prescribed
size. Its end signs are required only on nonzero multiplicities. -/
theorem integer_cut_index {G : Cube → ℂ} {g : Cube → ℝ}
    (cg : Continuous G) (cs : Continuous g) (M : MovingMultiplicity G)
    (s : Finset ℤ) (nz : 0∉s) (all : ∀ z, M.m z≠0 → M.m z∈s)
    (h : ℤ → Cube → ℝ) (ch : ∀ k, Continuous (h k))
    (sign : ∀ k (z : MovingZero G), h k z.val = if M.m z=k then -1 else 1)
    (low : ∀ z, M.m z≠0 → z.val.1=0 → g z.val<0)
    (high : ∀ z, M.m z≠0 → z.val.1=1 → 0<g z.val) :
    ∀ᶠ n : ℕ in atTop, integerScalarCutFlux G g s h n =
      2*π*((M.slice 0).index (continuous_movingSlice cg 0):ℝ) := by
  have eq := integerScalarCutFlux_from_ends cg cs s nz h ch sign M.clear low high
  have hs : (M.slice 1).IsSupport s := ⟨nz,fun z e => all (liftZero 1 z) e⟩
  have read : ∀ᶠ n : ℕ in atTop, integerFaceFlux G s h n 1 =
      2*π*((M.slice 1).index (continuous_movingSlice cg 1):ℝ) :=
    (M.slice 1).index_read (continuous_movingSlice cg 1) hs
      (fun k x => h k (1,x)) (fun k => (ch k).comp (continuous_const.prodMk continuous_id))
      (fun k z => sign k (liftZero 1 z))
  filter_upwards [eq,read] with n a b
  rw [a,b,← M.index_transport cg]

end SquarePeg.ObliqueCut
end
