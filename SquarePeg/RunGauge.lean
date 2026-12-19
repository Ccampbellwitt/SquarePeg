import SquarePeg.ArcGauge

/-! Running radii on moving intervals, including arbitrary radial returns. -/
namespace SquarePeg.Run
open Set Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {γ : ℝ → Y}

/-- Radius about the indicated mark of the arc between two parameters in either order. -/
def radius (γ : ℝ → Y) (x y z : ℝ) : ℝ :=
  sSup ((fun t => dist (γ t) (γ z)) '' Icc (min x y) (max x y))

theorem continuous_radius {T : Type*} [TopologicalSpace T]
    (hc : Continuous γ) {u v w : T → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun x => radius γ (u x) (v x) (w x)) := by
  let I := Icc (0:ℝ) 1
  let p (x : T) (s : ℝ) := min (u x) (v x) + s * (max (u x) (v x) - min (u x) (v x))
  let f (x : T) (s : ℝ) := dist (γ (p x s)) (γ (w x))
  have hk : IsCompact I := isCompact_Icc
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f p
    fun_prop
  refine (hk.continuous_sSup (f := f) hf).congr ?_
  intro x
  have he : p x '' I = Icc (min (u x) (v x)) (max (u x) (v x)) := by
    apply Subset.antisymm
    · rintro _ ⟨s,hs,rfl⟩
      have hh := sub_nonneg.mpr (min_le_max (a := u x) (b := v x))
      unfold p
      exact ⟨le_add_of_nonneg_right (mul_nonneg hs.1 hh),
        by linarith [mul_le_mul_of_nonneg_right hs.2 hh]⟩
    · have hpp : Continuous (p x) := by unfold p; fun_prop
      simpa [p,I] using intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hpp.continuousOn
  unfold radius
  rw [← he, image_image]

theorem dist_le_radius (hc : Continuous γ) {t x y : ℝ} (z : ℝ)
    (ht : t ∈ Icc (min x y) (max x y)) :
    dist (γ t) (γ z) ≤ radius γ x y z :=
  le_csSup (isCompact_Icc.image (hc.dist (continuous_const (y := γ z)))).bddAbove ⟨t,ht,rfl⟩

theorem radius_le {x y z r : ℝ} (h : ∀ t ∈ Icc (min x y) (max x y), dist (γ t) (γ z) ≤ r) :
    radius γ x y z ≤ r := by
  apply csSup_le ((nonempty_Icc.mpr min_le_max).image _)
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

@[simp] theorem radius_self (γ : ℝ → Y) (x z : ℝ) :
    radius γ x x z = dist (γ x) (γ z) := by simp [radius]

theorem radius_swap (γ : ℝ → Y) (x y z : ℝ) :
    radius γ x y z = radius γ y x z := by simp only [radius, min_comm x y, max_comm x y]

private theorem radius_le_union (hc : Continuous γ) {x y u z : ℝ}
    (h : radius γ x u z ≤ radius γ u y z) :
    radius γ x y z ≤ radius γ u y z := by
  apply radius_le
  intro t ht
  by_cases hu : t ∈ Icc (min u y) (max u y)
  · exact dist_le_radius hc z hu
  apply le_trans _ h
  apply dist_le_radius hc
  simp only [mem_Icc, min_le_iff, le_max_iff] at ht hu ⊢
  rcases le_total t u with h'|h'
  · exact ⟨Or.inl (ht.1.resolve_right (fun e => hu ⟨Or.inr e,Or.inl h'⟩)),Or.inr h'⟩
  · exact ⟨Or.inr h',Or.inl (ht.2.resolve_right (fun e => hu ⟨Or.inl h',Or.inr e⟩))⟩

theorem radius_eq (hc : Continuous γ) {x y u z t : ℝ}
    (h₀ : t ∈ Icc (min x y) (max x y)) (h₁ : t ∈ Icc (min u y) (max u y))
    (hs : radius γ x u z ≤ dist (γ t) (γ z)) :
    radius γ u y z = radius γ x y z := by
  apply le_antisymm
  · apply radius_le_union hc
    rw [radius_swap γ u x]
    exact hs.trans (dist_le_radius hc _ h₀)
  · exact radius_le_union hc (hs.trans (dist_le_radius hc _ h₁))

/-- A strictly submaximal endpoint may be moved locally with no change in the
running radius, even with a moving opposite endpoint. -/
theorem eventually_radius {T : Type*} [TopologicalSpace T] (hc : Continuous γ)
    {u v : T → ℝ} (hu : Continuous u) (hv : Continuous v) {p : T} {t : ℝ}
    (ht : min (u p) (v p) < t ∧ t < max (u p) (v p))
    (hs : dist (γ (u p)) (γ (v p)) < dist (γ t) (γ (v p))) :
    ∀ᶠ x in 𝓝 p, radius γ (u x) (v x) (v x) = radius γ (u p) (v x) (v x) := by
  have c : Continuous (fun _ : T => u p) := continuous_const
  have hr := continuous_radius hc c hu hv
  have hs' : radius γ (u p) (u p) (v p) < dist (γ t) (γ (v p)) := by simpa
  filter_upwards [hr.continuousAt.eventually_lt
      (continuous_const.dist (hc.comp hv)).continuousAt hs',
    (c.min hv).continuousAt.eventually_lt continuousAt_const ht.1,
    continuousAt_const.eventually_lt (c.max hv).continuousAt ht.2,
    (hu.min hv).continuousAt.eventually_lt continuousAt_const ht.1,
    continuousAt_const.eventually_lt (hu.max hv).continuousAt ht.2] with x h a b d e
  exact radius_eq hc ⟨a.le,b.le⟩ ⟨d.le,e.le⟩ h.le

/-- Use the opposite endpoint as center whenever the extended prediction
parameter lands outside the interval. On intermediate values a clamped
reflection keeps the gauge continuous through both ends and the diagonal. -/
def gauge (γ : ℝ → Y) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  radius γ (min p.1 (g p)) (max p.2 (g p)) (min p.2 (max p.1 (p.1+p.2-g p)))

variable {g : ℝ × ℝ → ℝ}

theorem continuous_gauge (hc : Continuous γ) (hg : Continuous g) :
    Continuous (gauge γ g) := by
  unfold gauge
  apply continuous_radius hc <;> fun_prop

theorem gauge_diag (γ : ℝ → Y) {a : ℝ} (ha : g (a,a) = a) : gauge γ g (a,a) = 0 := by
  simp [gauge,ha]

theorem gauge_bound (hc : Continuous γ) (g : ℝ × ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    dist (γ a) (γ b) ≤ 2 * gauge γ g (a,b) := by
  let z := min b (max a (a+b-g (a,b)))
  refine (dist_triangle (γ a) (γ z) (γ b)).trans ?_
  rw [dist_comm (γ z), two_mul]
  exact add_le_add (dist_le_radius hc z ⟨(min_le_left ..).trans (min_le_left ..),
    hab.trans ((le_max_left ..).trans (le_max_right ..))⟩)
    (dist_le_radius hc z ⟨((min_le_left ..).trans (min_le_left ..)).trans hab,
    (le_max_left ..).trans (le_max_right ..)⟩)

theorem gauge_early (γ : ℝ → Y) {p : ℝ × ℝ} (he : g p ≤ p.1) (hp : p.1 ≤ p.2) :
    gauge γ g p = radius γ (g p) p.2 p.2 := by
  unfold gauge
  rw [min_eq_right he, max_eq_left (he.trans hp), min_eq_left (le_max_of_le_right (by linarith))]

theorem gauge_late (γ : ℝ → Y) {p : ℝ × ℝ} (he : p.2 ≤ g p) (hp : p.1 ≤ p.2) :
    gauge γ g p = radius γ (g p) p.1 p.1 := by
  unfold gauge
  rw [min_eq_left (hp.trans he), max_eq_right he,
    max_eq_left (show p.1+p.2-g p ≤ p.1 by linarith), min_eq_right hp, radius_swap]

theorem gauge_horizontal (hc : Continuous γ) (hg : Continuous g) {p : ℝ × ℝ}
    (he : g p < p.1) (hp : p.1 < p.2)
    (hs : dist (γ (g p)) (γ p.2) < dist (γ p.1) (γ p.2)) :
    ∀ᶠ q in 𝓝 p, gauge γ g q = radius γ (g p) q.2 q.2 := by
  have h := eventually_radius hc hg continuous_snd
    (p := p) ⟨(min_le_left ..).trans_lt he, hp.trans_le (le_max_right ..)⟩ hs
  filter_upwards [h, hg.continuousAt.eventually_lt continuous_fst.continuousAt he,
    continuous_fst.continuousAt.eventually_lt continuous_snd.continuousAt hp] with q hq h₁ h₂
  exact (gauge_early γ h₁.le h₂.le).trans hq

theorem gauge_vertical (hc : Continuous γ) (hg : Continuous g) {p : ℝ × ℝ}
    (he : p.2 < g p) (hp : p.1 < p.2)
    (hs : dist (γ (g p)) (γ p.1) < dist (γ p.2) (γ p.1)) :
    ∀ᶠ q in 𝓝 p, gauge γ g q = radius γ (g p) q.1 q.1 := by
  have h := eventually_radius hc hg continuous_fst
    (p := p) ⟨(min_le_right ..).trans_lt hp, he.trans_le (le_max_left ..)⟩ hs
  filter_upwards [h, continuous_snd.continuousAt.eventually_lt hg.continuousAt he,
    continuous_fst.continuousAt.eventually_lt continuous_snd.continuousAt hp] with q hq h₁ h₂
  exact (gauge_late γ h₁.le h₂.le).trans hq

/-- Apply to the closed set of active contacts together with the diagonal,
after extending the actual parameter across collapse by the diagonal value. -/
theorem extend_mark {S : Set (ℝ × ℝ)} (hS : IsClosed S) (f : S → ℝ)
    (hf : Continuous f) : ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ x : S, g x = f x := by
  obtain ⟨g,h⟩ := ContinuousMap.exists_restrict_eq hS (⟨f,hf⟩ : C(S,ℝ))
  exact ⟨g, g.continuous, fun x => DFunLike.congr_fun h x⟩

/-- Either order of the three marks is allowed. An arbitrary neighborhood
can enforce further strict conditions such as an additional ray mark. -/
theorem strict_retreat (hc : Continuous γ) {x y t k : ℝ}
    (hk : 0 < k) (ht : min x y < t ∧ t < max x y)
    (hs : dist (γ x) (γ y) < dist (γ t) (γ y))
    (he : dist (γ t) (γ y) = k * dist (γ x) (γ y))
    (bad : ¬ (IsLocalMin (fun r => dist (γ r) (γ y)) x ∧
              IsLocalMax (fun r => dist (γ r) (γ y)) t))
    {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 (x,t)) :
    ∃ u v, (u,v) ∈ N ∧ (u = x ∨ v = t) ∧ min u y < v ∧ v < max u y ∧
      radius γ u y y = radius γ x y y ∧ k * dist (γ u) (γ y) < dist (γ v) (γ y) := by
  by_contra h
  apply bad
  constructor
  · have hp : Continuous (fun u : ℝ => (u,t)) := continuous_id.prodMk continuous_const
    have hr := eventually_radius hc continuous_id (continuous_const (y := y)) (p := x) ht hs
    change ∀ᶠ u in 𝓝 x, dist (γ x) (γ y) ≤ dist (γ u) (γ y)
    filter_upwards [hp.continuousAt.preimage_mem_nhds hN, hr,
      (continuous_id.min continuous_const).continuousAt.eventually_lt continuousAt_const ht.1,
      continuousAt_const.eventually_lt (continuous_id.max continuous_const).continuousAt ht.2]
      with u hu hr' h₁ h₂
    by_contra! hlt
    exact h ⟨u,t,hu,Or.inr rfl,h₁,h₂,hr', by rw [he]; exact mul_lt_mul_of_pos_left hlt hk⟩
  · have hp : Continuous (fun v : ℝ => (x,v)) := continuous_const.prodMk continuous_id
    change ∀ᶠ v in 𝓝 t, dist (γ v) (γ y) ≤ dist (γ t) (γ y)
    filter_upwards [hp.continuousAt.preimage_mem_nhds hN, Ioo_mem_nhds ht.1 ht.2] with v hv hm
    by_contra! hlt
    exact h ⟨x,v,hv,Or.inl rfl,hm.1,hm.2,rfl,by rwa [← he]⟩

end
end SquarePeg.Run
