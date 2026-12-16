import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Complex.Basic

/-! # Assigning a side to each connected component of long chords

A common assignment produces both the continuous residuals used to cut
the edges and a continuous signed displacement on the entire parameter box.
No nonvanishing of the original residual is required.
-/

namespace SquarePeg.Exchange
open Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- Under failure of strict passage the negative components avoid every
point accumulated by positive samples. One assignment works for every
choice of the later thresholds, including components consisting of zeros. -/
theorem long_sign (d H : X → ℝ) (hd : Continuous d) (a : ℝ)
    (no_cross : ∀ x, H x < 0 → ∀ y ∈ connectedComponentIn {z | a < d z} x, H y ≤ 0) :
    ∃ σ : X → ℝ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      (∀ x, a < d x → ∀ᶠ y in 𝓝 x, σ y = σ x) ∧
      (∀ x ∈ closure {z | 0 < H z}, σ x = 1) ∧
      (∀ x, a < d x → 0 ≤ σ x * H x) ∧
      (∀ b : ℝ, a < b →
        Continuous (fun x => σ x * max (d x - b) 0) ∧
        ∀ x, σ x * max (d x - b) 0 = 0 ↔ d x ≤ b) ∧
      ∀ b : ℝ, a < b → ∃ S : X → ℝ, Continuous S ∧
        (∀ x, σ x = 1 ∨ d x ≤ a → S x = 1) ∧ (∀ x, b ≤ d x → S x = σ x) := by
  classical
  let U := {z | a < d z}
  have op : IsOpen U := isOpen_lt continuous_const hd
  let bad (x : X) := ∃ y ∈ connectedComponentIn U x, H y < 0
  let σ (x : X) : ℝ := if bad x then -1 else 1
  have val (x : X) : σ x = 1 ∨ σ x = -1 := by
    unfold σ
    split <;> simp
  have loc (x : X) (hx : a < d x) : ∀ᶠ y in 𝓝 x, σ y = σ x := by
    filter_upwards [connectedComponentIn_mem_nhds (op.mem_nhds (show x ∈ U from hx))] with y hy
    have h : bad x ↔ bad y := by unfold bad; rw [connectedComponentIn_eq hy]
    simp only [σ, h]
  have ns (x : X) (h : bad x) (z : X) (hz : z ∈ connectedComponentIn U x) : H z ≤ 0 := by
    obtain ⟨y,hy,hneg⟩ := h
    apply no_cross y hneg z
    rwa [connectedComponentIn_eq hy] at hz
  have cont (b : ℝ) (hb : a < b) : Continuous (fun x => σ x * max (d x - b) 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_or_ge a (d x) with hx | hx
    · apply ((continuous_const (y := σ x)).mul
        ((hd.sub (continuous_const (y := b))).max (continuous_const (y := (0 : ℝ))))).continuousAt.congr
      filter_upwards [loc x hx] with y hy
      simp [hy]
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (hx.trans_lt hb))] with y hy
      simp [max_eq_right (sub_nonpos.mpr (le_of_lt hy))]
  refine ⟨σ,val,loc,?_,?_,?_,?_⟩
  · intro x hx
    suffices ¬bad x by simp [σ,this]
    intro h
    obtain ⟨z,hz,_⟩ := id h
    have mem : x ∈ connectedComponentIn U x :=
      mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩)
    obtain ⟨y,hy,hpos⟩ := mem_closure_iff.mp hx _ op.connectedComponentIn mem
    exact not_lt.mpr (ns x h y hy) hpos
  · intro x hx
    by_cases h : bad x
    · simpa [σ,h] using ns x h x (mem_connectedComponentIn (show x ∈ U from hx))
    · have hn : 0 ≤ H x := le_of_not_gt (fun hn => h ⟨x,mem_connectedComponentIn hx,hn⟩)
      simpa [σ,h] using hn
  · intro b hb
    refine ⟨cont b hb,fun x => ?_⟩
    have hn : σ x ≠ 0 := by rcases val x with h|h <;> simp [h]
    rw [mul_eq_zero, or_iff_right hn, max_eq_right_iff, sub_nonpos]
  · intro b hb
    obtain ⟨c,hac,hcb⟩ := exists_between hb
    let R (x : X) := max (d x - c) 0
    let M (x : X) := max (b - c) (R x)
    have rc : Continuous R := (hd.sub continuous_const).max continuous_const
    have mc : Continuous M := continuous_const.max rc
    have mn (x : X) : M x ≠ 0 := (lt_of_lt_of_le (sub_pos.mpr hcb) (le_max_left _ _)).ne'
    refine ⟨fun x => 1 + (σ x * R x - R x) / M x,
      continuous_const.add (((cont c hac).sub rc).div mc mn),?_,?_⟩
    · rintro x (h|h)
      · simp [h]
      · simp [R,max_eq_right (sub_nonpos.mpr (h.trans hac.le))]
    · intro x hx
      have hr : R x = d x - c := max_eq_left (sub_nonneg.mpr (hcb.le.trans hx))
      have hm : M x = R x := max_eq_right (by rw [hr]; exact sub_le_sub_right hx c)
      have hn : R x ≠ 0 := hm ▸ mn x
      change 1 + (σ x * R x - R x) / M x = σ x
      rw [hm, sub_div, mul_div_cancel_right₀ _ hn, div_self hn, ← add_sub_assoc, add_comm, add_sub_cancel_right]

end SquarePeg.Exchange
