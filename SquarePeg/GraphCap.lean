import SquarePeg.GraphCone
import SquarePeg.GraphInverseStep

/-! Two compact cap arguments for a graph at an endpoint.
Area preservation and the local Jordan-domain inclusions are paper inputs. -/
noncomputable section
namespace SquarePeg.GraphCap
open Set GraphInverseStep

variable {K : Set (ℝ × ℝ)} {g : ℝ → ℝ} {m k d : ℝ}

/-- With the strict secant bound there is a slope strictly between
the cone and the smallest slope of an inverse displacement. -/
theorem slope_exists (hm : 0 ≤ m) (small : 0 < 1 - 2*m - m^2) :
    ∃ k : ℝ, m < k ∧ k*(1+m) < 1-m := by
  have pos : 0 < 1+m := by linarith
  have h : m < (1-m)/(1+m) := (lt_div_iff₀ pos).mpr (by linarith)
  obtain ⟨k,lo,hi⟩ := exists_between h
  exact ⟨k,lo,(lt_div_iff₀ pos).mp hi⟩

/-- A compact cap of the closed domain cannot map into itself with
unchanged area when a point on the far face is approached by interior
points and every preimage of that point must start farther out.
The only area input is strict loss upon omitting an interior point. -/
theorem no_inward_cap {H : ℝ × ℝ → ℝ × ℝ} {area : Set (ℝ × ℝ) → ℝ}
    (ck : IsCompact K) (ch : Continuous H) (maps : MapsTo H K K)
    (pres : area (H '' K) = area K)
    (loss : ∀ L ⊆ K, IsCompact L → ∀ z ∈ interior K, z ∉ L → area L < area K)
    {z : ℝ × ℝ} (face : z ∈ closure (interior K))
    (cap : ∀ x ∈ K, x.1 ≤ z.1)
    (retreat : ∀ x ∈ K, H x = z → (H x).1 < x.1) : False := by
  have c := ck.image ch
  have full : interior K ⊆ H '' K := by
    intro y hy
    by_contra miss
    exact (loss _ (image_subset_iff.mpr maps) c y hy miss).ne pres
  obtain ⟨x,hx,eq⟩ := closure_minimal full c.isClosed face
  have lt := retreat x hx eq
  rw [eq] at lt
  exact not_le.mpr lt (cap x hx)

/-- The cap has arbitrarily small positive graph marks and satisfies
the score bound v ≤ m t. On a sufficiently short part of its lower
boundary choose U separately for each B. The last hypothesis is precisely
the inverse interior inclusion for P, restricted to the chosen placements.
No continuous choice of partners or lower bound on steps is used. -/
theorem no_outward_cap (ck : IsCompact K) (hm : 0 ≤ m)
    (small : 0 < 1 - 2*m - m^2) (lip : ∀ a b, |g a - g b| ≤ m * |a-b|)
    (zero : g 0 = 0) (hd : 0 < d)
    (graph : ∀ t : ℝ, 0 < t → t < d → (t,g t) ∈ K)
    (cone : ∀ z ∈ K, z.2 ≤ m*z.1)
    (lift : ∀ t v : ℝ, (t,v) ∈ K → 0 < t → t < d →
      (∀ w : ℝ, (t,w) ∈ K → w ≤ v) →
      ∃ u : ℝ, g (u - (v - g u)) < g u - (u-t) ∧
        ∀ a b, Y g a b = (t - (v - g u), v - (u-t)) → X g a b ∈ K) : False := by
  obtain ⟨k,mk,hk⟩ := slope_exists hm small
  have kp : 0 < k+m := by linarith
  have pos : 0 < (k-m)*d/(k+m) := div_pos (mul_pos (sub_pos.mpr mk) hd) kp
  obtain ⟨δ,hδ,hcut⟩ := exists_between (lt_min hd pos)
  obtain ⟨dd,ds⟩ := lt_min_iff.mp hcut
  have hlow := (abs_le.mp (lip δ 0)).1
  rw [zero,sub_zero,sub_zero,abs_of_pos hδ] at hlow
  have hstart : (m-k)*d < g δ-k*δ := by
    linarith only [hlow,(lt_div_iff₀ kp).mp ds]
  let score : ℝ × ℝ → ℝ := fun z => z.2 - k*z.1
  have cont : Continuous score := continuous_snd.sub (continuous_const.mul continuous_fst)
  let E := K ∩ {z | δ ≤ z.1}
  have ce : IsCompact E := ck.inter_right (isClosed_le continuous_const continuous_fst)
  have seed : (δ,g δ) ∈ E := ⟨graph δ hδ dd,le_refl δ⟩
  obtain ⟨⟨t,v⟩,mem,top⟩ := ce.exists_isMaxOn ⟨_,seed⟩ cont.continuousOn
  have dp : δ ≤ t := mem.2
  have td : t < d := by
    have high : g δ-k*δ ≤ v-k*t := top seed
    have bound : v ≤ m*t := cone _ mem.1
    by_contra! far
    linarith only [hstart,high,bound,mul_le_mul_of_nonpos_left far (sub_nonpos.mpr mk.le)]
  have vert : ∀ w : ℝ, (t,w) ∈ K → w ≤ v := by
    intro w hw
    have upper : w-k*t ≤ v-k*t := top (show (t,w) ∈ E from ⟨hw,dp⟩)
    exact (sub_le_sub_iff_right _).mp upper
  obtain ⟨u,inside,back⟩ := lift t v mem.1 (hδ.trans_le dp) td vert
  obtain ⟨a,b,eq,dx,inc⟩ := exists_inverse_step hm small hk lip rfl inside
  exact not_le.mpr inc (top (show X g a b ∈ E from ⟨back a b eq,dp.trans dx.le⟩))

end SquarePeg.GraphCap
