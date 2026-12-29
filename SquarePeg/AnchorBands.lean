import SquarePeg.AnchorScore
import SquarePeg.AnchorCount
import SquarePeg.RightAngleSupport

/-! A single balanced crossing realizes every interior rank of a
finite set of marks. The second endpoint is confined to a specified
interval relative to the first. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange Slanted
open scoped Classical

/-- The open reverse arc has fewer than k marks, but closing it
brings the count to at least k. The endpoints are counted only once. -/
def AtRank (s : Finset Circle) (k : ℕ) (p : Pair) : Prop :=
  (s.filter fun a => 0 < score a p).card < k ∧
    k ≤ (s.filter fun a => 0 ≤ score a p).card

private theorem short_arc_bound (s : Finset Circle) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ π ∧ ∀ u : Circle,
      (s.filter fun a => 0 ≤ score a (u * Circle.exp δ,u)).card ≤ 1 := by
  have sep (p : Pair) : ∃ ε : ℝ, 0 < ε ∧
      (p.1 ≠ p.2 → ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ u : Circle,
        0 ≤ score p.1 (u * Circle.exp δ,u) →
        0 ≤ score p.2 (u * Circle.exp δ,u) → False) := by
    by_cases h : p.1 = p.2
    · exact ⟨1,one_pos,fun ne => (ne h).elim⟩
    obtain ⟨e,he,ok⟩ := score_separate h
    exact ⟨e,he,fun _ => ok⟩
  choose ε pos ok using sep
  let S := insert ((1,1) : Pair) (s ×ˢ s)
  have ne : S.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  obtain ⟨p,_,hmin⟩ := Finset.exists_min_image S ε ne
  let δ := min π (ε p)
  have dp : 0 < δ := lt_min pi_pos (pos p)
  refine ⟨δ,dp,min_le_left _ _,fun u => Finset.card_le_one.mpr ?_⟩
  intro a ha b hb
  obtain ⟨am,h1⟩ := Finset.mem_filter.mp ha
  obtain ⟨bm,h2⟩ := Finset.mem_filter.mp hb
  have pm : (a,b) ∈ S := Finset.mem_insert_of_mem (Finset.mem_product.mpr ⟨am,bm⟩)
  by_contra h
  exact ok (a,b) h δ dp ((min_le_right _ _).trans (hmin _ pm)) u h1 h2

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

/-- Choose the connected set and separation margin before the rank. -/
theorem balanced_ranks (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ)))
    (s : Finset Circle) :
    ∃ (K : Set Pair) (r : ℝ), IsCompact K ∧ IsConnected K ∧ 0 < r ∧
      (∀ p ∈ K, p ∈ inside γ ρ ∧ direction γ ρ p = Circle.exp (π/4) ∧
        r ≤ margin γ ρ p) ∧
      ∀ k : ℕ, 2 ≤ k → k < s.card → ∃ p ∈ K, AtRank s k p ∧
        ∃ a ∈ s, p.1 = a ∨ p.2 = a := by
  obtain ⟨x,_,em⟩ := mark_essential d cg inj miss ess
  obtain ⟨δ,dp,ds,bound⟩ := short_arc_bound s
  obtain ⟨K,r,ck,conn,rp,data,onto⟩ := balanced_slab d cg inj miss em dp ds
    (r := 2*π-δ) (by linarith) (by linarith)
  obtain ⟨u,lo⟩ := onto δ ⟨le_rfl,by linarith⟩
  obtain ⟨v,hi⟩ := onto (2*π-δ) ⟨by linarith,le_rfl⟩
  have sub : K ⊆ inside γ ρ := fun p hp => pathComponentIn_subset (data p hp).1
  refine ⟨K,r,ck,conn,rp,fun p hp => ⟨sub hp,(data p hp).2.1,(data p hp).2.2.1⟩,?_⟩
  intro k hk hs
  have start : k ≤ (s.filter fun a => 0 < score a (u,u * Circle.exp δ)).card := by
    have cnt := Finset.filter_card_add_filter_neg_card_eq_card (s := s)
      (fun a => 0 < score a (u,u * Circle.exp δ))
    have e : (s.filter fun a => ¬ 0 < score a (u,u * Circle.exp δ)) =
        s.filter fun a => 0 ≤ score a (u * Circle.exp δ,u) := by
      apply Finset.filter_congr
      intro a _
      have sw := score_swap a (u,u * Circle.exp δ)
      dsimp only at sw
      rw [sw,neg_nonneg,not_lt]
    rw [e] at cnt
    have short := bound u
    omega
  have finish : (s.filter fun a => 0 ≤ score a (v,v * Circle.exp (2*π-δ))).card < k := by
    have short := bound (v * Circle.exp (2*π-δ))
    rw [mul_assoc,← Circle.exp_add,sub_add_cancel,Circle.exp_two_pi,mul_one] at short
    exact short.trans_lt hk
  obtain ⟨p,hp,l,h,a,ha,za⟩ := AnchorCount.crossing_zero conn.isPreconnected s score
    (fun a _ => (score_cont a).continuousOn) k lo hi start finish
  exact ⟨p,hp,⟨l,h⟩,a,ha,(score_zero (sub hp).1).mp za⟩

private theorem inside_depth {a : ℂ} {n : Circle} (d : Defining γ ρ)
    (sup : ∀ b : Circle, depth n (γ b) ≤ depth n a)
    {z : ℂ} (hz : 0 < ρ z) : depth n z < depth n a := by
  have dc : Continuous (depth n) := depth_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨b,hb,hi⟩ := d.region.exists_isMaxOn ⟨z,hz.le⟩ dc.continuousOn
  have zb : ρ b = 0 := by
    apply le_antisymm _ hb
    by_contra! h
    obtain ⟨_,w,_,hw,_,lt⟩ := perturb d n h
    exact not_le.mpr lt (hi hw)
  obtain ⟨v,rfl⟩ := (d.zero _).mp zb
  obtain ⟨_,w,_,hw,_,lt⟩ := perturb d n hz
  exact lt.trans_le ((hi hw).trans (sup v))

/-- Either prediction may be separated from the open convex hull
by a direction chosen for this pair. No support at either endpoint
is necessary. -/
theorem square_of_rank_separation (d : Defining γ ρ) (cg : Continuous γ)
    (inj : Function.Injective γ)
    (wind : ¬ HasCenteredSquare (range γ) → Essential ∅ (halfTest (phase γ ρ)))
    (s : Finset Circle) (k : ℕ) (hk : 2 ≤ k) (hs : k < s.card)
    (sep : ∀ p ∈ distinct, AtRank s k p → ∃ n : Circle, ∀ b,
      depth n (γ b) ≤ max (depth n (first (γ p.1) (γ p.2)))
        (depth n (second (γ p.1) (γ p.2)))) : HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨K,_,_,_,_,data,ranks⟩ := balanced_ranks d cg inj miss (wind miss) s
  obtain ⟨p,hp,rank,_⟩ := ranks k hk hs
  have ins := (data p hp).1
  obtain ⟨n,sup⟩ := sep p ins.1 rank
  obtain ⟨l,r⟩ := inside_readings ins
  rcases le_total (depth n (first (γ p.1) (γ p.2)))
      (depth n (second (γ p.1) (γ p.2))) with h | h
  · simp only [max_eq_right h] at sup
    exact (inside_depth d sup r).false
  · simp only [max_eq_left h] at sup
    exact (inside_depth d sup l).false

/-- Only one transverse inequality on the partner intervals at a
single rank is needed. There is no graph or tangent hypothesis. -/
theorem square_of_rank_supports (d : Defining γ ρ) (cg : Continuous γ)
    (inj : Function.Injective γ)
    (wind : ¬ HasCenteredSquare (range γ) → Essential ∅ (halfTest (phase γ ρ)))
    (s : Finset Circle) (k : ℕ) (hk : 2 ≤ k) (hs : k < s.card)
    (guards : ∀ a ∈ s, ∃ n : Circle, (∀ b, depth n (γ b) ≤ depth n (γ a)) ∧
      ∀ p ∈ distinct, AtRank s k p → (p.1 = a ∨ p.2 = a) →
        Y n (γ p.2) ≤ Y n (γ p.1)) : HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨K,_,_,_,_,data,ranks⟩ := balanced_ranks d cg inj miss (wind miss) s
  obtain ⟨p,hp,rank,a,ha,hit⟩ := ranks k hk hs
  obtain ⟨n,sup,side⟩ := guards a ha
  have ins := (data p hp).1
  have weak := side p ins.1 rank hit
  obtain ⟨l,r⟩ := inside_readings ins
  rcases hit with e | e
  · have bad := inside_depth d sup l
    rw [(coords n _ _).1,← e] at bad
    linarith
  · have bad := inside_depth d sup r
    rw [(coords n _ _).2.2.1,← e] at bad
    linarith

end SquarePeg.Quadrant
