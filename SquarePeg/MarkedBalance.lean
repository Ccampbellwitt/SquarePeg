import SquarePeg.ProjectionLimit

/-!
# Selecting a connected family with a prescribed distance ratio

On a compact space of configurations let p be the share assigned to
moving the first prediction. Giving it no share makes it exact, and
giving it everything makes the other prediction exact. A connected
cover for each continuous choice of p then gives a connected cover
for every prescribed relative distance, with both actual signs fixed.
-/

namespace SquarePeg.Exchange
open Set

variable {X Y : Type*} [MetricSpace X] [TopologicalSpace Y]

private theorem one_side (u : X → ℝ) (hu : Continuous u) {S : Set X}
    (hs : IsConnected S) (nz : ∀ x ∈ S, u x ≠ 0) :
    ∃ b : Bool, ∀ x ∈ S, (if b then u x else -u x) = |u x| := by
  by_cases h : ∃ x ∈ S, u x < 0
  · obtain ⟨x,hx,neg⟩ := h
    refine ⟨false,fun y hy => (abs_of_nonpos ?_).symm⟩
    by_contra! pos
    obtain ⟨z,hz,eq⟩ := hs.isPreconnected.intermediate_value hx hy hu.continuousOn
      (show (0:ℝ) ∈ Icc (u x) (u y) from ⟨neg.le,pos.le⟩)
    exact nz z hz eq
  · push_neg at h
    exact ⟨true,fun x hx => (abs_of_nonneg (h x hx)).symm⟩

private theorem finite_choice {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ℝ → Prop)
    (mono : ∀ i ε δ, ε ≤ δ → P i ε → P i δ)
    (all : ∀ ε, 0 < ε → ∃ i, P i ε) :
    ∃ i, ∀ ε, 0 < ε → P i ε := by
  by_contra! h
  choose e pos fail using h
  obtain ⟨k,_,small⟩ := Finset.univ.exists_min_image e Finset.univ_nonempty
  obtain ⟨i,hi⟩ := all _ (pos k)
  exact fail i (mono i _ _ (small i (Finset.mem_univ i)) hi)

private theorem clamp_estimate {s t ε p : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (he : 0 < ε)
    (p0 : p = 0 → s = 1) (p1 : p = 1 → s = 0)
    (fix : p = max 0 (min 1 (s + (s - t) / ε))) :
    0 < s ∧ s < 1 ∧ |s - t| ≤ ε := by
  have lo : 0 < s + (s - t) / ε := by
    by_contra! h
    have eq := p0 (fix.trans (max_eq_left ((min_le_right _ _).trans h)))
    have q := div_nonneg (show 0 ≤ s - t by linarith [ht.2]) he.le
    linarith
  have hi : s + (s - t) / ε < 1 := by
    by_contra! h
    rw [min_eq_left h,max_eq_right zero_le_one] at fix
    have eq := p1 fix
    have q := div_nonpos_of_nonpos_of_nonneg (show s - t ≤ 0 by linarith [ht.1]) he.le
    linarith
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · by_contra! hn
    linarith [div_nonpos_of_nonpos_of_nonneg (show s - t ≤ 0 by linarith [ht.1]) he.le]
  · by_contra! hn
    linarith [div_nonneg (show 0 ≤ s - t by linarith [ht.2]) he.le]
  · have h := (le_div_iff₀ he).mp (show -1 ≤ (s - t) / ε by linarith [hs.2])
    linarith
  · have h := (div_le_iff₀ he).mp (show (s - t) / ε ≤ 1 by linarith [hs.1])
    linarith

variable [CompactSpace X] [T1Space Y]

/-- The base can retain all direction and separator parameters. The
feedback hypothesis applies before prescribing the ratio. The conclusion
does not identify a terminal exact hit with an extension mark. -/
theorem marked_balance (base : X → Y) (hb : Continuous base)
    (p u v t : X → ℝ) (hu : Continuous u) (hv : Continuous v)
    (ht : Continuous t) (bt : ∀ x, t x ∈ Icc (0:ℝ) 1)
    (apart : ∀ x, 0 < |u x| + |v x|)
    (p0 : ∀ x, p x = 0 → u x = 0) (p1 : ∀ x, p x = 1 → v x = 0)
    (cover : ∀ w : X → ℝ, Continuous w → (∀ x, w x ∈ Icc (0:ℝ) 1) →
      ∃ S : Set X, IsConnected S ∧ base '' S = univ ∧ ∀ x ∈ S, p x = w x) :
    ∃ (T : Set X) (b c : Bool), IsCompact T ∧ IsConnected T ∧ base '' T = univ ∧
      ∀ x ∈ T, (if b then u x else -u x) = |u x| ∧
        (if c then v x else -v x) = |v x| ∧ |v x| = t x * (|u x| + |v x|) := by
  let s := fun x => |v x| / (|u x| + |v x|)
  have hs : Continuous s := hv.abs.div (hu.abs.add hv.abs) (fun x => (apart x).ne')
  have bs (x) : s x ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (abs_nonneg _) (apart x).le,(div_le_iff₀ (apart x)).mpr ?_⟩
    linarith [abs_nonneg (u x)]
  have zero (x) (h : u x = 0) : s x = 1 := by
    apply (div_eq_iff (apart x).ne').mpr
    simp [h]
  have one (x) (h : v x = 0) : s x = 0 := by simp [s,h]
  let g := fun (i : Bool × Bool) x => |s x - t x| +
    abs ((if i.1 then u x else -u x) - |u x|) + abs ((if i.2 then v x else -v x) - |v x|)
  let P := fun i ε => ∃ S : Set X, IsConnected S ∧ base '' S = univ ∧ ∀ x ∈ S, g i x ≤ ε
  have all (ε : ℝ) (he : 0 < ε) : ∃ i, P i ε := by
    let w := fun x => max 0 (min 1 (s x + (s x - t x) / ε))
    have hw : Continuous w :=
      continuous_const.max (continuous_const.min (hs.add ((hs.sub ht).div_const _)))
    obtain ⟨S,hS,im,fix⟩ := cover w hw (fun _ =>
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩)
    have est (x) (hx : x ∈ S) :=
      clamp_estimate (bs x) (bt x) he
        (fun e => zero x (p0 x e)) (fun e => one x (p1 x e)) (fix x hx)
    obtain ⟨b,be⟩ := one_side u hu hS (fun x hx h => (est x hx).2.1.ne (zero x h))
    obtain ⟨c,ce⟩ := one_side v hv hS (fun x hx h => (est x hx).1.ne' (one x h))
    refine ⟨(b,c),S,hS,im,fun x hx => ?_⟩
    simpa only [g,be x hx,ce x hx,sub_self,abs_zero,add_zero] using (est x hx).2.2
  obtain ⟨i,approx⟩ := finite_choice P (by
    rintro i ε δ h ⟨S,c,f,a⟩
    exact ⟨S,c,f,fun x hx => (a x hx).trans h⟩) all
  have hg : Continuous (g i) := by
    have cu : Continuous (fun x => if i.1 then u x else -u x) := by
      cases h : i.1 <;> simp [hu,hu.neg]
    have cv : Continuous (fun x => if i.2 then v x else -v x) := by
      cases h : i.2 <;> simp [hv,hv.neg]
    exact (((hs.sub ht).abs).add (cu.sub hu.abs).abs).add (cv.sub hv.abs).abs
  obtain ⟨T,co,cn,proj,exactg⟩ := projection_limit base hb _ hg
    (by intro x; unfold g; positivity) approx
  refine ⟨T,i.1,i.2,co,cn,proj,fun x hx => ?_⟩
  have eq := exactg x hx
  unfold g at eq
  rw [add_eq_zero_iff_of_nonneg (by positivity) (abs_nonneg _),
    add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _),
    abs_eq_zero,abs_eq_zero,abs_eq_zero,sub_eq_zero,sub_eq_zero,sub_eq_zero] at eq
  exact ⟨eq.1.2,eq.2,(div_eq_iff (apart x).ne').mp eq.1.1⟩

end SquarePeg.Exchange
