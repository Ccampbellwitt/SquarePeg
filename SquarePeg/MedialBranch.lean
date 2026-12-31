import SquarePeg.MedialContact
import SquarePeg.CenterRays
import Mathlib.Topology.Instances.Int

/-!
# Fixed cuts on a branch carrying nonzero degree

The input separates a discrete index from the metric information.
Only the two cuts at a *later* center are used along each comparison.
Neither a continuous nearest selection nor an arc in the space of
marked configurations is required.
-/
noncomputable section
namespace SquarePeg.MedialBranch

open Set Filter Topology CenterRays MedialContact

/-- The discrete index is locally constant while both cuts are clear.
The positive threshold rules out a mark on a nearest contact.
Branch time is extended constantly to the left if necessary. -/
structure Data (K : ℝ) where
  center : ℝ → ℂ
  rad : ℝ → ℝ
  terminal : ℂ
  marks : ℝ → Set ℂ
  times : ℕ → ℝ
  left : ℕ → ℂ
  right : ℕ → ℂ
  arc : ℕ → Set ℂ
  idx : ℕ → ℝ → ℤ
  large : 1 < K
  pos : ∀ t, 0 < rad t
  late : Tendsto times atTop atTop
  limit : Tendsto (fun n => center (times n)) atTop (𝓝 terminal)
  vanish : Tendsto (fun n => rad (times n)) atTop (𝓝 0)
  shrink : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ arc n, dist z terminal < ε
  closed : ∀ t, IsClosed (marks t)
  far : ∀ t b, b ∈ marks t → K*rad t < ‖center t - b‖
  nearL : ∀ n, ‖center (times n) - left n‖ = rad (times n)
  nearR : ∀ n, ‖center (times n) - right n‖ = rad (times n)
  degree : ∀ n, idx n (times n) ≠ 0
  support : ∀ n t, idx n t ≠ 0 → ∃ b ∈ marks t, b ∈ arc n
  cont : ∀ n, ContinuousOn (idx n) {t | left n ∉ marks t ∧ right n ∉ marks t}

variable {K : ℝ} (d : Data K)

theorem pin {t : ℝ} {n : ℕ} (le : t ≤ d.times n) (start : d.idx n t = 0) :
    ∃ s ∈ Ico t (d.times n), d.left n ∈ d.marks s ∨ d.right n ∈ d.marks s := by
  have gap := mul_lt_mul_of_pos_right d.large (d.pos (d.times n))
  have miss (b : ℂ) (eq : ‖d.center (d.times n) - b‖ = d.rad (d.times n)) :
      b ∉ d.marks (d.times n) := by
    intro h
    have f := d.far _ _ h
    linarith
  by_contra! avoid
  have sub : Icc t (d.times n) ⊆ {s | d.left n ∉ d.marks s ∧ d.right n ∉ d.marks s} := by
    intro s hs
    rcases hs.2.eq_or_lt with e|l
    · rw [e]
      exact ⟨miss _ (d.nearL _),miss _ (d.nearR _)⟩
    exact avoid s ⟨hs.1,l⟩
  have eq := isPreconnected_Icc.constant ((d.cont n).mono sub)
    (left_mem_Icc.mpr le) (right_mem_Icc.mpr le)
  exact d.degree n (eq.symm.trans start)

theorem eventually_zero {t : ℝ} (miss : d.terminal ∉ d.marks t) :
    ∀ᶠ n in atTop, d.idx n t = 0 := by
  obtain ⟨ε,pos,ball⟩ := Metric.isOpen_iff.mp (d.closed t).isOpen_compl _ miss
  filter_upwards [d.shrink ε pos] with n hn
  by_contra ne
  obtain ⟨b,hb,h⟩ := d.support n t ne
  exact (ball (Metric.mem_ball.mpr (hn b h))) hb

/-- Every sufficiently late prescribed pair forces a strict metric
violation somewhere between the initial and final centers. -/
theorem excursion (t : ℝ) :
    ∀ᶠ n in atTop, ∃ s ∈ Ico t (d.times n),
      K*d.rad s < ‖d.center s - d.center (d.times n)‖ + d.rad (d.times n) := by
  have l := d.late.eventually (eventually_gt_atTop t)
  by_cases h : d.terminal ∈ d.marks t
  · have lim : Tendsto (fun n => ‖d.center t - d.center (d.times n)‖ +
        d.rad (d.times n)) atTop (𝓝 ‖d.center t - d.terminal‖) := by
      simpa only [add_zero] using
        (((tendsto_const_nhds (x := d.center t)).sub d.limit).norm.add d.vanish)
    filter_upwards [l,lim.eventually (lt_mem_nhds (d.far _ _ h))] with n hn e
    exact ⟨t,⟨le_rfl,hn⟩,e⟩
  filter_upwards [l,eventually_zero d h] with n hn e
  obtain ⟨s,hs,hit⟩ := pin d (le_of_lt hn) e
  refine ⟨s,hs,?_⟩
  have est (b : ℂ) (hb : b ∈ d.marks s)
      (eq : ‖d.center (d.times n) - b‖ = d.rad (d.times n)) :
      K*d.rad s < ‖d.center s - d.center (d.times n)‖ + d.rad (d.times n) := by
    rw [← eq]
    exact (d.far s b hb).trans_le (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  exact hit.elim (fun hp => est _ hp (d.nearL n)) (fun hq => est _ hq (d.nearR n))

/-- With arclength as the majorant, the deficit from the steep
radius-drop bound exceeds a positive multiple of the final radius. -/
theorem slope (L : ℝ → ℝ)
    (length : ∀ s u, s < u → ‖d.center s - d.center u‖ ≤ L u - L s) (t : ℝ) :
    ∀ᶠ n in atTop, ∃ s ∈ Ico t (d.times n),
      K*(d.rad s - d.rad (d.times n)) + (K-1)*d.rad (d.times n) <
        L (d.times n) - L s := by
  filter_upwards [excursion d t] with n hn
  obtain ⟨s,hs,e⟩ := hn
  exact ⟨s,hs,by linarith only [e,length _ _ hs.2]⟩

/-- Clearance of both fixed cuts throughout the comparison forces
a genuine mark on every slice to lie on the later boundary arc. -/
theorem locked_arc {n : ℕ} {t : ℝ} (le : t ≤ d.times n)
    (short : ∀ s ∈ Ico t (d.times n),
      ‖d.center s - d.center (d.times n)‖ + d.rad (d.times n) ≤ K*d.rad s) :
    ∃ b ∈ d.marks t, b ∈ d.arc n := by
  apply d.support
  intro eq
  obtain ⟨s,hs,hit⟩ := pin d le eq
  have no (b : ℂ) (h : b ∈ d.marks s)
      (e : ‖d.center (d.times n) - b‖ = d.rad (d.times n)) : False := by
    have ub := norm_sub_le_norm_sub_add_norm_sub (d.center s) (d.center (d.times n)) b
    rw [e] at ub
    exact not_le_of_gt (d.far _ _ h) (ub.trans (short _ hs))
  exact hit.elim (fun h => no _ h (d.nearL _)) (fun h => no _ h (d.nearR _))

/-- The wide pair and the index use the same center and the same
two cuts, so the width estimate applies to the actual bracket. -/
theorem bracket_width {n : ℕ}
    (wide : K * ‖(d.left n - d.center (d.times n)) +
        (d.right n - d.center (d.times n))‖ ≤ 2 * d.rad (d.times n)) :
    ∃ b ∈ d.marks (d.times n), b ∈ d.arc n ∧
      ((K^2-1)*d.rad (d.times n)^2 < ‖b-d.left n‖^2 ∨
       (K^2-1)*d.rad (d.times n)^2 < ‖b-d.right n‖^2) := by
  obtain ⟨b,hb,ha⟩ := d.support _ _ (d.degree n)
  have lb := d.far _ _ hb
  have l := d.nearL n
  have r := d.nearR n
  rw [norm_sub_rev] at lb l r
  have e := wide_pair d.large (d.pos _) l r wide lb
  exact ⟨b,hb,ha,by simpa only [sub_sub_sub_cancel_right] using e⟩

theorem threshold : (1+k)^2-1 = 2+2*k := by nlinarith only [kk]


/-- A wide contact pair has a chord longer than the radius. -/
theorem long_chord {p q : ℂ} {r : ℝ} (large : 2 < K) (pr : 0 < r)
    (left : ‖p‖ = r) (wide : K * ‖p+q‖ ≤ 2*r) : r < ‖q-p‖ := by
  have e := mul_lt_mul_of_pos_right large pr
  have gap : ‖p+q‖ < r :=
    lt_of_mul_lt_mul_left (lt_of_le_of_lt wide e) (by linarith : 0 ≤ K)
  have b := norm_sub_le (p+q) (q-p)
  rw [show p+q-(q-p) = 2*p by ring,norm_mul,Complex.norm_ofNat,left] at b
  linarith

/-- At a fixed contact, other nearest contacts become relatively close
as the radii shrink. Even sparse sequences with varying normals are ruled out. -/
theorem fixed_contact {G : Set ℂ} {z : ℂ} {r : ℕ → ℝ} {n p : ℕ → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (pos : ∀ i, 0 < r i) (lim : Tendsto r atTop (𝓝 0))
    (unit : ∀ i, ‖n i‖ = 1)
    (a : ∀ i, Near G (z+(r i : ℂ)*n i) z)
    (b : ∀ i, Near G (z+(r i : ℂ)*n i) (p i))
    (sep : ∀ i, δ * r i ≤ ‖p i-z‖) : False := by
  have mem (i) : n i ∈ Metric.sphere (0 : ℂ) 1 := by
    simp only [Metric.mem_sphere,dist_zero_right,unit]
  obtain ⟨v,_,φ,mono,c⟩ := (isCompact_sphere _ _).tendsto_subseq mem
  obtain ⟨j,hj⟩ := Metric.tendsto_atTop.mp c (δ/8) (by positivity)
  obtain ⟨i,hi,small⟩ := ((eventually_ge_atTop j).and
    ((lim.comp mono.tendsto_atTop).eventually
      (gt_mem_nhds (show 0 < r (φ j)/2 by have := pos (φ j); positivity)))).exists
  change r (φ i) < r (φ j)/2 at small
  have close := dist_triangle_right (n (φ i)) (n (φ j)) v
  rw [dist_eq_norm] at close
  have h : ‖n (φ i)-n (φ j)‖ < δ/4 := by
    have hi' : dist (n (φ i)) v < δ/8 := hj _ hi
    have hj' : dist (n (φ j)) v < δ/8 := hj _ le_rfl
    linarith
  have bound := tangent_bound (pos (φ i)) (show 2*r (φ i) ≤ r (φ j) by linarith)
    (a (φ j)) (a (φ i)) (b (φ i))
  nlinarith only [sep (φ i),bound,mul_lt_mul_of_pos_left h (pos (φ i))]

end SquarePeg.MedialBranch
end
