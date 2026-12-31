import SquarePeg.EndpointPaths

/-! A common local cover for surviving grid edges and refined subfaces.
The nonzero-mask roots alone need side clearance. -/

noncomputable section
namespace SquarePeg.BoxWinding
open Real Filter Mirror Grid DiagonalMeans Set Metric
open scoped unitInterval Topology

theorem uniform_endpoint_neighborhood {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Box,
      ((∀ b c d e : Box, dist b a < δ → dist c a < δ →
          dist d a < δ → dist e a < δ →
          faceChange (F b) (F c) (F d) (F e) = 0) ∧
       (∀ p : I → Box, Continuous p → (∀ t, dist (p t) a < δ) →
          (∀ t, F (p t) ≠ 0) ∧
          change (F ∘ p) = delta (F (p 0)) (F (p 1)))) ∨
      (∀ x, dist x a < δ → Inside x ∧ h x < 0) ∨
      (∀ x, dist x a < δ → 0 < h x) := by
  have op : IsOpen {x : Box | Inside x} :=
    ((isOpen_ne.preimage continuous_fst).inter
      ((isOpen_ne.preimage continuous_fst).inter
        ((isOpen_ne.preimage continuous_snd).inter
          (isOpen_ne.preimage continuous_snd))))
  let good := fun U : Set Box =>
    ((∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
        faceChange (F a) (F b) (F c) (F d) = 0) ∧
      (∀ p : I → Box, Continuous p → (∀ t, p t ∈ U) →
        (∀ t, F (p t) ≠ 0) ∧
        change (F ∘ p) = delta (F (p 0)) (F (p 1)))) ∨
    (∀ x ∈ U, Inside x ∧ h x < 0) ∨ (∀ x ∈ U, 0 < h x)
  let cover := {U : Set Box | IsOpen U ∧ good U}
  have full : (univ : Set Box) ⊆ ⋃₀ cover := by
    intro x _
    by_cases hx : F x = 0
    · rcases lt_or_gt_of_ne (sep x hx) with neg | pos
      · exact mem_sUnion.mpr ⟨{y | Inside y ∧ h y < 0},
          ⟨op.inter (isOpen_lt ch continuous_const), .inr (.inl (fun _ hy => hy))⟩,
          clear x hx neg,neg⟩
      · exact mem_sUnion.mpr ⟨{y | 0 < h y},
          ⟨isOpen_lt continuous_const ch,.inr (.inr (fun _ hy => hy))⟩,pos⟩
    obtain ⟨r,hr,law⟩ := delta_curl hx
    obtain ⟨s,hs,loc⟩ := local_path_delta hx
    let η := min r (min s (dist (0:ℂ) (F x)))
    have hη : 0 < η := lt_min hr (lt_min hs (dist_pos.mpr (Ne.symm hx)))
    have le₁ : η ≤ r := min_le_left _ _
    have le₂ : η ≤ s := (min_le_right r _).trans (min_le_left s _)
    have le₃ : η ≤ dist (0:ℂ) (F x) :=
      (min_le_right r _).trans (min_le_right s _)
    refine mem_sUnion.mpr ⟨F ⁻¹' ball (F x) η,
      ⟨isOpen_ball.preimage cf,.inl ⟨?_,?_⟩⟩,mem_ball_self hη⟩
    · intro a ha b hb c hc d hd
      exact law _ _ _ _ ((show dist (F a) (F x) < η from ha).trans_le le₁)
        ((show dist (F b) (F x) < η from hb).trans_le le₁)
        ((show dist (F c) (F x) < η from hc).trans_le le₁)
        ((show dist (F d) (F x) < η from hd).trans_le le₁)
    · intro p cp hp
      have near (t : I) : dist (F (p t)) (F x) < η := hp t
      refine ⟨?_,loc (F ∘ p) (cf.comp cp) (fun t => (near t).trans_le le₂)⟩
      intro t e
      have bad := (near t).trans_le le₃
      rw [e] at bad
      exact lt_irrefl _ bad
  obtain ⟨δ,hd,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  refine ⟨δ,hd,fun a => ?_⟩
  obtain ⟨U,hU,sub⟩ := small a (mem_univ a)
  rcases hU.2 with ⟨q,p⟩ | neg | pos
  · exact .inl ⟨fun b c d e hb hc hd he => q _ (sub hb) _ (sub hc) _ (sub hd) _ (sub he),
      fun v cv hv => p v cv (fun t => sub (hv t))⟩
  · exact .inr (.inl (fun y hy => neg y (sub hy)))
  · exact .inr (.inr (fun y hy => pos y (sub hy)))

/-- Opposite masks, or a selected cell touching a wall, force an
entire small edge to be clear. -/
theorem uniform_surviving_path {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : Box, dist b a < δ →
      ∀ p : I → Box, Continuous p → (∀ t, dist (p t) a < δ) →
      (¬ (h a < 0 ↔ h b < 0) ∨ (h a < 0 ∧ ∃ t, ¬ Inside (p t))) →
      (∀ t, F (p t) ≠ 0) ∧
      change (F ∘ p) = delta (F (p 0)) (F (p 1)) := by
  obtain ⟨δ,hd,loc⟩ := uniform_endpoint_neighborhood cf ch sep clear
  refine ⟨δ,hd,?_⟩
  intro a b hb p cp hp survive
  have self : dist a a < δ := by simp [hd]
  rcases loc a with quiet | neg | pos
  · exact quiet.2 p cp hp
  · rcases survive with bad | ⟨_,t,nt⟩
    · exact (bad (iff_of_true (neg a self).2 (neg b hb).2)).elim
    · exact (nt (neg (p t) (hp t)).1).elim
  · rcases survive with bad | ⟨na,_,_⟩
    · exact (bad (iff_of_false (pos a self).asymm (pos b hb).asymm)).elim
    · exact ((pos a self).asymm na).elim

/-- The local quiet-curl assertion is stronger than requiring an
exact reading from the endpoints of a single edge. -/
theorem uniform_surviving_ball {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b x : Box, dist b a < δ → dist x a < δ →
      (¬ (h a < 0 ↔ h b < 0) ∨ (h a < 0 ∧ ¬ Inside x)) →
      ∀ q r s t : Box, dist q a < δ → dist r a < δ →
        dist s a < δ → dist t a < δ → faceChange (F q) (F r) (F s) (F t) = 0 := by
  obtain ⟨δ,hd,loc⟩ := uniform_endpoint_neighborhood cf ch sep clear
  refine ⟨δ,hd,?_⟩
  intro a b x hb hx survive
  have self : dist a a < δ := by simp [hd]
  rcases loc a with quiet | neg | pos
  · exact quiet.1
  · rcases survive with bad | ⟨_,nt⟩
    · exact (bad (iff_of_true (neg a self).2 (neg b hb).2)).elim
    · exact (nt (neg x hx).1).elim
  · rcases survive with bad | ⟨na,_⟩
    · exact (bad (iff_of_false (pos a self).asymm (pos b hb).asymm)).elim
    · exact ((pos a self).asymm na).elim

/-- A sufficiently fine subface has the same weighted curl under the
inherited coarse mask as under its own sampled mask. -/
theorem uniform_subface_mask {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b c d e : Box,
      dist b a < δ → dist c a < δ → dist d a < δ → dist e a < δ →
      (if h a < 0 then (1:ℝ) else 0) * faceChange (F b) (F c) (F d) (F e) =
        (if h b < 0 then (1:ℝ) else 0) * faceChange (F b) (F c) (F d) (F e) := by
  obtain ⟨δ,hd,loc⟩ := uniform_endpoint_neighborhood cf ch sep clear
  refine ⟨δ,hd,?_⟩
  intro a b c d e hb hc he hf
  have self : dist a a < δ := by simp [hd]
  rcases loc a with quiet | neg | pos
  · simp [quiet.1 b c d e hb hc he hf]
  · rw [if_pos (neg a self).2,if_pos (neg b hb).2]
  · rw [if_neg (pos a self).asymm,if_neg (pos b hb).asymm]

def endpointSegment (a b t : I) : I :=
  ⟨(1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ), by
    have ht := sub_nonneg.mpr t.property.2
    refine ⟨add_nonneg (mul_nonneg ht a.property.1)
      (mul_nonneg t.property.1 b.property.1),?_⟩
    calc
      _ ≤ (1-(t:ℝ))*1 + (t:ℝ)*1 := add_le_add
        (mul_le_mul_of_nonneg_left a.property.2 ht)
        (mul_le_mul_of_nonneg_left b.property.2 t.property.1)
      _ = 1 := by ring⟩

theorem endpointSegment_cont (a b : I) : Continuous (endpointSegment a b) := by
  have c : Continuous (fun t : I => (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)) := by fun_prop
  exact c.subtype_mk _

@[simp] theorem endpointSegment_zero (a b : I) : endpointSegment a b 0 = a := by
  apply Subtype.ext
  simp [endpointSegment]
@[simp] theorem endpointSegment_one (a b : I) : endpointSegment a b 1 = b := by
  apply Subtype.ext
  simp [endpointSegment]

theorem endpointSegment_dist_left (a b t : I) :
    dist (endpointSegment a b t) a ≤ dist b a := by
  change dist ((1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)) (a:ℝ) ≤ dist (b:ℝ) (a:ℝ)
  simp only [Real.dist_eq]
  rw [show (1-(t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ)-(a:ℝ) = (t:ℝ)*((b:ℝ)-(a:ℝ)) by ring,
    abs_mul,abs_of_nonneg t.property.1]
  exact mul_le_of_le_one_left (abs_nonneg _) t.property.2

def verticalPath (n j k : ℕ) (t : I) : Box :=
  (node n j,endpointSegment (node n k) (node n (k+1)) t)
def horizontalPath (n j k : ℕ) (t : I) : Box :=
  (endpointSegment (node n j) (node n (j+1)) t,node n k)

theorem verticalPath_cont (n j k : ℕ) : Continuous (verticalPath n j k) :=
  continuous_const.prodMk (endpointSegment_cont _ _)
theorem horizontalPath_cont (n j k : ℕ) : Continuous (horizontalPath n j k) :=
  (endpointSegment_cont _ _).prodMk continuous_const

theorem verticalPath_near {n j J k : ℕ} (hn : 0 < n) (hk : k < n)
    (near : dist (node n J) (node n j) ≤ 1/(n:ℝ)) (t : I) :
    dist (verticalPath n J k t) (node n j,node n k) ≤ 1/(n:ℝ) := by
  change max (dist (node n J) (node n j))
    (dist (endpointSegment (node n k) (node n (k+1)) t) (node n k)) ≤ _
  exact max_le near ((endpointSegment_dist_left _ _ _).trans (node_step hn hk).le)

theorem horizontalPath_near {n j k K : ℕ} (hn : 0 < n) (hj : j < n)
    (near : dist (node n K) (node n k) ≤ 1/(n:ℝ)) (t : I) :
    dist (horizontalPath n j K t) (node n j,node n k) ≤ 1/(n:ℝ) := by
  change max (dist (endpointSegment (node n j) (node n (j+1)) t) (node n j))
    (dist (node n K) (node n k)) ≤ _
  exact max_le ((endpointSegment_dist_left _ _ _).trans (node_step hn hj).le) near

def EdgePathGood (F : Box → ℂ) (p : I → Box) : Prop :=
  (∀ t, F (p t) ≠ 0) ∧ change (F ∘ p) = delta (F (p 0)) (F (p 1))

/-- Exact continuous angle changes on every surviving internal or
outer mesh edge. Unselected side zeros are permitted. -/
theorem uniform_grid_surviving_paths {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → 1/(n:ℝ) < δ →
      (∀ j J k, k < n → dist (node n J) (node n j) ≤ 1/(n:ℝ) →
        (¬ (h (node n j,node n k) < 0 ↔ h (node n J,node n k) < 0) ∨
          (h (node n j,node n k) < 0 ∧ (node n J = 0 ∨ node n J = 1))) →
        EdgePathGood F (verticalPath n J k)) ∧
      (∀ j k K, j < n → dist (node n K) (node n k) ≤ 1/(n:ℝ) →
        (¬ (h (node n j,node n k) < 0 ↔ h (node n j,node n K) < 0) ∨
          (h (node n j,node n k) < 0 ∧ (node n K = 0 ∨ node n K = 1))) →
        EdgePathGood F (horizontalPath n j K)) := by
  obtain ⟨δ,hd,loc⟩ := uniform_surviving_path cf ch sep clear
  refine ⟨δ,hd,?_⟩
  intro n hn hs
  constructor
  · intro j J k hk near survive
    let a : Box := (node n j,node n k)
    let b : Box := (node n J,node n k)
    have ab : dist b a < δ := by
      change max (dist (node n J) (node n j)) (dist (node n k) (node n k)) < δ
      rw [dist_self]
      exact max_lt (near.trans_lt hs) hd
    unfold EdgePathGood
    apply loc a b ab (verticalPath n J k) (verticalPath_cont _ _ _)
      (fun t => (verticalPath_near hn hk near t).trans_lt hs)
    rcases survive with diff | ⟨sel,wall⟩
    · exact Or.inl diff
    · refine Or.inr ⟨sel,0,?_⟩
      intro ins
      rcases wall with e | e
      · exact ins.1 e
      · exact ins.2.1 e
  · intro j k K hj near survive
    let a : Box := (node n j,node n k)
    let b : Box := (node n j,node n K)
    have ab : dist b a < δ := by
      change max (dist (node n j) (node n j)) (dist (node n K) (node n k)) < δ
      rw [dist_self]
      exact max_lt hd (near.trans_lt hs)
    unfold EdgePathGood
    apply loc a b ab (horizontalPath n j K) (horizontalPath_cont _ _ _)
      (fun t => (horizontalPath_near hn hj near t).trans_lt hs)
    rcases survive with diff | ⟨sel,wall⟩
    · exact Or.inl diff
    · refine Or.inr ⟨sel,0,?_⟩
      intro ins
      rcases wall with e | e
      · exact ins.2.2.1 e
      · exact ins.2.2.2 e

end SquarePeg.BoxWinding
end
