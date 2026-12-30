import SquarePeg.GridCube
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Flux with unrestricted end masks

The negative part of a continuous separator carries the same angular
flux on both ends. The separator may have either sign there. If the
end maps agree and the separator changes sign, the two equal fluxes
add to the full circulation. Each is a whole number of turns.
-/

noncomputable section
namespace SquarePeg.Grid
open Real Filter
open scoped unitInterval

/-- Circulation with the same orientation as `curl₁`. -/
def faceChange (a b c d : ℂ) : ℝ :=
  (delta b d - delta a c) - (delta c d - delta a b)

theorem exp_faceChange (a b c d : ℂ) : Circle.exp (faceChange a b c d) = 1 := by
  simp only [faceChange, delta, Circle.exp_sub, Circle.exp_arg]
  exact div_eq_one.mpr (div_div_div_comm _ _ _ _)

private theorem turns_of_exp_one {x : ℝ} (hx : Circle.exp x = 1) :
    ∃ m : ℤ, x = 2 * π * (m : ℝ) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hx.trans Circle.exp_zero.symm)
  exact ⟨m, by rw [hm, zero_add, mul_comm]⟩

/-- Elementary face at a fixed value of the first coordinate. -/
def faceCurl (G : Cube → ℂ) (n : ℕ) (t : I) (j k : ℕ) : ℝ :=
  faceChange (G (t, node n j, node n k)) (G (t, node n (j+1), node n k))
    (G (t, node n j, node n (k+1))) (G (t, node n (j+1), node n (k+1)))

theorem faceCurl_turns (G : Cube → ℂ) (n : ℕ) (t : I) (j k : ℕ) :
    ∃ m : ℤ, faceCurl G n t j k = 2 * π * (m : ℝ) :=
  turns_of_exp_one (exp_faceChange _ _ _ _)

section Local

open Set Metric

private def AwayFromSides (x : Cube) : Prop :=
  x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1

/-- Only faces with nonzero circulation need sign control. A single
radius works for all three orientations and for the neighboring cell. -/
private theorem uniform_mask {G : Cube → ℂ} {h : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h)
    (nz : ∀ x, G x = 0 → h x < 0 → AwayFromSides x) (sep : ∀ x, G x = 0 → h x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b c d : Cube,
      dist b a < δ → dist c a < δ → dist d a < δ →
      faceChange (G a) (G b) (G c) (G d) ≠ 0 →
      (∀ y, dist y a < δ → (h y < 0 ↔ h a < 0)) ∧ h a ≠ 0 ∧ (h a < 0 → AwayFromSides a) := by
  have op : IsOpen {x : Cube | AwayFromSides x} :=
    ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
        ((isOpen_ne.preimage (continuous_snd.comp continuous_snd)).inter
          (isOpen_ne.preimage (continuous_snd.comp continuous_snd)))))
  let good := fun U : Set Cube =>
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U, faceChange (G a) (G b) (G c) (G d) = 0) ∨
    (∀ x ∈ U, AwayFromSides x ∧ h x < 0) ∨
    (∀ x ∈ U, 0 < h x)
  let cover := {U | IsOpen U ∧ good U}
  have full : (univ : Set Cube) ⊆ ⋃₀ cover := by
    intro x _
    by_cases hx : G x = 0
    · rcases lt_or_gt_of_ne (sep x hx) with neg | pos
      · refine mem_sUnion.mpr ⟨{y | AwayFromSides y ∧ h y < 0},
          ⟨?_, .inr (.inl (fun _ hy => hy))⟩, nz x hx neg, neg⟩
        exact op.inter (isOpen_lt ch continuous_const)
      · refine mem_sUnion.mpr ⟨{y | 0 < h y},
          ⟨isOpen_lt continuous_const ch, .inr (.inr (fun _ hy => hy))⟩, pos⟩
    obtain ⟨r,hr,cancel⟩ := delta_curl hx
    exact mem_sUnion.mpr ⟨G ⁻¹' ball (G x) r, ⟨isOpen_ball.preimage cg, .inl
      (fun a ha b hb c hc d hd => cancel _ _ _ _ ha hb hc hd)⟩, mem_ball_self hr⟩
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  refine ⟨δ,hδ,fun a b c d hb hc hd hne => ?_⟩
  obtain ⟨U,hU,sub⟩ := small a (mem_univ a)
  have ha := sub (mem_ball_self hδ)
  rcases hU.2 with curl | neg | pos
  · exact (hne (curl a ha b (sub hb) c (sub hc) d (sub hd))).elim
  · obtain ⟨mid,lt⟩ := neg a ha
    exact ⟨fun y hy => iff_of_true (neg y (sub hy)).2 lt, lt.ne, fun _ => mid⟩
  · have lt := pos a ha
    exact ⟨fun y hy => iff_of_false (pos y (sub hy)).asymm lt.asymm, lt.ne',
      fun n => (lt.asymm n).elim⟩

/-- Nonzero circulation requires a nonzero separator value at the base,
for all orientations of fine faces, including faces on the ends. -/
theorem faceChange_nonzero_mask {G : Cube → ℂ} {h : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h)
    (nz : ∀ x, G x = 0 → x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1)
    (sep : ∀ x, G x = 0 → h x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b c d : Cube,
      dist b a < δ → dist c a < δ → dist d a < δ →
      faceChange (G a) (G b) (G c) (G d) ≠ 0 → h a ≠ 0 := by
  obtain ⟨δ,hδ,gate⟩ := uniform_mask cg ch (fun x hx _ => nz x hx) sep
  exact ⟨δ,hδ,fun a b c d hb hc hd hn => (gate a b c d hb hc hd hn).2.1⟩

end Local

open Finset

/-- Sum the faces based at a vertex where the separator is negative. -/
def maskedFaceFlux (G : Cube → ℂ) (h : Cube → ℝ) (n : ℕ) (t : I) : ℝ :=
  ∑ j ∈ range n, ∑ k ∈ range n,
    (if h (t, node n j, node n k) < 0 then (1 : ℝ) else 0) * faceCurl G n t j k

private theorem exp_range_one {f : ℕ → ℝ} (n : ℕ) (hf : ∀ i, Circle.exp (f i) = 1) :
    Circle.exp (∑ i ∈ range n, f i) = 1 := by
  induction n with
  | zero => simp [Circle.exp_zero]
  | succ n ih => rw [sum_range_succ, Circle.exp_add, ih, hf, one_mul]

theorem maskedFaceFlux_turns (G : Cube → ℂ) (h : Cube → ℝ) (n : ℕ) (t : I) :
    ∃ m : ℤ, maskedFaceFlux G h n t = 2 * π * (m : ℝ) := by
  apply turns_of_exp_one
  unfold maskedFaceFlux
  refine exp_range_one n fun j => exp_range_one n fun k => ?_
  by_cases hs : h (t, node n j, node n k) < 0
  · rw [if_pos hs, one_mul]
    exact exp_faceChange _ _ _ _
  · rw [if_neg hs, zero_mul, Circle.exp_zero]

private def alongFirst (G : Cube → ℂ) (n : ℕ) : Array :=
  fun i j k => delta (G (point n i j k)) (G (point n (i+1) j k))

private def alongSecond (G : Cube → ℂ) (n : ℕ) : Array :=
  fun i j k => delta (G (point n i j k)) (G (point n i (j+1) k))

private def alongThird (G : Cube → ℂ) (n : ℕ) : Array :=
  fun i j k => delta (G (point n i j k)) (G (point n i j (k+1)))

/-- Sign conservation between the ends for all fine grids. The second
conclusion allows exact complementation even if the separator vanishes
somewhere on each end. -/
theorem selected_masked_cube_flux {G : Cube → ℂ} {h : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h)
    (nz : ∀ x, G x = 0 → h x < 0 → x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1)
    (sep : ∀ x, G x = 0 → h x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, maskedFaceFlux G h n 0 = maskedFaceFlux G h n 1 ∧
      ∀ (t : I) (j k : ℕ), j < n → k < n → faceCurl G n t j k ≠ 0 →
        h (t, node n j, node n k) ≠ 0 := by
  obtain ⟨δ,hδ,gate⟩ := uniform_mask cg ch nz sep
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)] with n hn hs
  have same (s : I) : dist s s < δ := by simp [hδ]
  have fwd {i : ℕ} (hi : i < n) : dist (node n (i+1)) (node n i) < δ := by
    rw [node_step hn hi]
    exact hs
  have back {i : ℕ} (hi : i < n) : dist (node n i) (node n (i+1)) < δ := by
    rw [dist_comm]
    exact fwd hi
  let check₁ := fun (t : I) (j k : ℕ) (hj : j < n) (hk : k < n) =>
    gate (t,node n j,node n k) (t,node n (j+1),node n k)
      (t,node n j,node n (k+1)) (t,node n (j+1),node n (k+1))
      (max_lt (same t) (max_lt (fwd hj) (same (node n k))))
      (max_lt (same t) (max_lt (same (node n j)) (fwd hk)))
      (max_lt (same t) (max_lt (fwd hj) (fwd hk)))
  let check₂ := fun (i j k : ℕ) (hi : i < n) (hk : k < n) =>
    gate (point n i j k) (point n i j (k+1))
      (point n (i+1) j k) (point n (i+1) j (k+1))
      (max_lt (same (node n i)) (max_lt (same (node n j)) (fwd hk)))
      (max_lt (fwd hi) (max_lt (same (node n j)) (same (node n k))))
      (max_lt (fwd hi) (max_lt (same (node n j)) (fwd hk)))
  let check₃ := fun (i j k : ℕ) (hi : i < n) (hj : j < n) =>
    gate (point n i j k) (point n (i+1) j k)
      (point n i (j+1) k) (point n (i+1) (j+1) k)
      (max_lt (fwd hi) (max_lt (same (node n j)) (same (node n k))))
      (max_lt (same (node n i)) (max_lt (fwd hj) (same (node n k))))
      (max_lt (fwd hi) (max_lt (fwd hj) (same (node n k))))
  refine ⟨?_, fun t j k hj hk hc => (check₁ t j k hj hk hc).2.1⟩
  let P : Array := fun i j k => if h (point n i j k) < 0 then 1 else 0
  have eq := masked_flux_weighted (P := P) (u := alongFirst G n)
    (v := alongSecond G n) (w := alongThird G n) (N := n)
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
    (fun i k hi hk => by
      by_cases neg : h (point n i 0 k) < 0
      · have e : curl₂ (alongFirst G n) (alongSecond G n) (alongThird G n) i 0 k = 0 := by
          by_contra hc
          exact ((check₂ i 0 k hi hk hc).2.2 neg).1 (node_zero n)
        simp [P,e]
      · simp [P,neg])
    (fun i k hi hk => by
      by_cases neg : h (point n i n k) < 0
      · have e : curl₂ (alongFirst G n) (alongSecond G n) (alongThird G n) i n k = 0 := by
          by_contra hc
          exact ((check₂ i n k hi hk hc).2.2 neg).2.1 (node_last hn)
        simp [P,e]
      · simp [P,neg])
    (fun i j hi hj => by
      by_cases neg : h (point n i j 0) < 0
      · have e : curl₃ (alongFirst G n) (alongSecond G n) (alongThird G n) i j 0 = 0 := by
          by_contra hc
          exact ((check₃ i j 0 hi hj hc).2.2 neg).2.2.1 (node_zero n)
        simp [P,e]
      · simp [P,neg])
    (fun i j hi hj => by
      by_cases neg : h (point n i j n) < 0
      · have e : curl₃ (alongFirst G n) (alongSecond G n) (alongThird G n) i j n = 0 := by
          by_contra hc
          exact ((check₃ i j n hi hj hc).2.2 neg).2.2.2 (node_last hn)
        simp [P,e]
      · simp [P,neg])
  change maskedFaceFlux G h n (node n 0) = maskedFaceFlux G h n (node n n) at eq
  rwa [node_zero, node_last hn] at eq

/-- All-zero side clearance is a special case of selected clearance. -/
theorem masked_cube_flux {G : Cube → ℂ} {h : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h)
    (nz : ∀ x, G x = 0 → x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1)
    (sep : ∀ x, G x = 0 → h x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, maskedFaceFlux G h n 0 = maskedFaceFlux G h n 1 ∧
      ∀ (t : I) (j k : ℕ), j < n → k < n → faceCurl G n t j k ≠ 0 →
        h (t, node n j, node n k) ≠ 0 := by
  exact selected_masked_cube_flux cg ch (fun x hx _ => nz x hx) sep

/-- The unmasked initial sum equals the oriented circulation at the edges. -/
theorem initial_face_sum (G : Cube → ℂ) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, ∑ k ∈ range n, faceCurl G n 0 j k) =
    (∑ k ∈ range n, (edge (fun t => G (0,1,t)) n k -
      edge (fun t => G (0,0,t)) n k)) -
    (∑ j ∈ range n, (edge (fun t => G (0,t,1)) n j -
      edge (fun t => G (0,t,0)) n j)) := by
  simpa only [curl₁, d₂, d₃, alongSecond, alongThird, point, node_zero,
    node_last hn, edge, faceCurl, faceChange] using
    face_sum n 0 (alongFirst G n) (alongSecond G n) (alongThird G n)

/-- Complementary masks count every face of nonzero circulation once. -/
private theorem split_end_masks {G : Cube → ℂ} {h : Cube → ℝ} {n : ℕ}
    (same : ∀ j k : I, G (1,j,k) = G (0,j,k))
    (flip : ∀ j k : I, h (1,j,k) = -h (0,j,k))
    (sep : ∀ j k, j < n → k < n → faceCurl G n 0 j k ≠ 0 →
      h (0,node n j,node n k) ≠ 0) :
    (∑ j ∈ range n, ∑ k ∈ range n, faceCurl G n 0 j k) =
      maskedFaceFlux G h n 0 + maskedFaceFlux G h n 1 := by
  unfold maskedFaceFlux
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  have he : faceCurl G n 1 j k = faceCurl G n 0 j k := by simp only [faceCurl, same]
  rw [he, flip]
  by_cases hc : faceCurl G n 0 j k = 0
  · simp [hc]
  rcases lt_or_gt_of_ne (sep j k (mem_range.mp hj) (mem_range.mp hk) hc) with neg | pos
  · rw [if_pos neg, if_neg (not_lt.mpr (neg_nonneg.mpr neg.le)), one_mul, zero_mul, add_zero]
  · rw [if_neg pos.asymm, if_pos (neg_lt_zero.mpr pos), zero_mul, one_mul, zero_add]

/-- A periodic complex map with an antiperiodic separator has even
winding on the initial boundary, as measured by any sufficiently fine
angular grid. No nonvanishing assumption is needed inside either face. -/
theorem even_cube_flux {G : Cube → ℂ} {h : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h)
    (nz : ∀ x, G x = 0 → x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1)
    (sep : ∀ x, G x = 0 → h x ≠ 0)
    (same : ∀ j k : I, G (1,j,k) = G (0,j,k))
    (flip : ∀ j k : I, h (1,j,k) = -h (0,j,k)) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℤ,
      (∑ k ∈ range n, (edge (fun t => G (0,1,t)) n k -
        edge (fun t => G (0,0,t)) n k)) -
      (∑ j ∈ range n, (edge (fun t => G (0,t,1)) n j -
        edge (fun t => G (0,t,0)) n j)) = 2 * π * (2 * (m : ℝ)) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), masked_cube_flux cg ch nz sep] with n hn eq
  obtain ⟨m,hm⟩ := maskedFaceFlux_turns G h n 0
  refine ⟨m, ?_⟩
  rw [← initial_face_sum G hn, split_end_masks same flip (eq.2 0), ← eq.1, hm]
  ring

end SquarePeg.Grid
