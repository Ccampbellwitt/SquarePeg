import SquarePeg.AcuteTests
import SquarePeg.GermTranslation

/-! # A compact test interval for a pinned complementary triangle

When the predicted right vertex is between the acute endpoints at
every small terminal gap, the resulting arc contains directed secants
testing every nonzero translation direction on one fixed positive
gap interval. No limiting tangent or radial monotonicity is used.
-/

namespace SquarePeg.Exchange
open Set Complex GermTranslation

private theorem four_secants {e v : ℂ} (he : e ≠ 0) (hv : v ≠ 0) :
    0 < det e v ∨ 0 < det (I / 2 * e) v ∨
    0 < det (-(1/4) * e) v ∨ 0 < det (-I / 8 * e) v := by
  by_contra! h
  obtain ⟨a,b,c,d⟩ := h
  simp [det] at a b c d
  have u : e.re * v.im - e.im * v.re = 0 := by linarith
  have w : e.im * v.im + e.re * v.re = 0 := by linarith
  have pos := mul_pos (normSq_pos.mpr he) (normSq_pos.mpr hv)
  rw [normSq_apply,normSq_apply] at pos
  linarith [congrArg (fun x : ℝ => x^2) u,congrArg (fun x : ℝ => x^2) w]

/-- The earlier endpoint has parameter p-s, the later p-t. Their
predicted right vertices are obtained by multiplying the two vectors
based at γ(p) by (1+i)/2. The block works for v and for -v. -/
theorem terminal_pin_block {γ : ℝ → ℂ} {p r : ℝ} (hr : 0 < r)
    (inj : InjOn γ (Icc (p-r) p))
    (pin : ∀ t ∈ Ioo 0 r, betweenAcute γ (p-t) p) :
    ∃ l b : ℝ, 0 < l ∧ l < b ∧ b < r ∧
      ∀ v : ℂ, v ≠ 0 → ∃ s ∈ Icc l b, ∃ t ∈ Icc l b, t < s ∧
        0 < det (((1+I)/2) * (γ (p-t) - γ (p-s))) v := by
  let x := fun t => γ (p-t) - γ p
  let k : ℂ := (1+I)/2
  have step (t : ℝ) (ht : t ∈ Ioo 0 r) :
      ∃ u ∈ Ioo 0 r, u < t ∧ x u = k * x t := by
    obtain ⟨q,hq,e⟩ := pin t ht
    refine ⟨p-q,⟨by linarith [hq.2],by linarith [hq.1,ht.2]⟩,by linarith [hq.1],?_⟩
    unfold x k
    rw [sub_sub_cancel,e]
    ring
  obtain ⟨a,ha⟩ := exists_between hr
  have h : a ∈ Ioo 0 r := ha
  obtain ⟨b,hb,ab,eb⟩ := step a h
  obtain ⟨c,hc,bc,ec⟩ := step b hb
  obtain ⟨d,hd,cd,ed⟩ := step c hc
  obtain ⟨e,he,de,ee⟩ := step d hd
  obtain ⟨f,hf,ef,ef'⟩ := step e he
  obtain ⟨g,hg,fg,eg⟩ := step f hf
  obtain ⟨j,hj,gj,ej⟩ := step g hg
  have nz : x a ≠ 0 := sub_ne_zero.mpr (inj.ne
    ⟨by linarith [ha.2],by linarith [ha.1]⟩ ⟨by linarith,le_rfl⟩ (by linarith [ha.1]))
  have sq : k^2 = I/2 := by
    unfold k
    rw [div_pow,add_sq,I_sq]
    ring
  have fourth : k^4 = -(1/4) := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,sq,div_pow,I_sq]
    ring
  have sixth : k^6 = -I/8 := by
    change k^(4+2) = -I/8
    rw [pow_add,fourth,sq]
    ring
  have delta (s t : ℝ) (ht : x t = k * x s) :
      k * (γ (p-t) - γ (p-s)) = -(1/2) * x s := by
    rw [show γ (p-t) - γ (p-s) = x t - x s by unfold x; ring,ht]
    linear_combination (x s) * sq
  refine ⟨j,a,hj.1,by linarith,ha.2,fun v hv => ?_⟩
  change ∃ s ∈ Icc j a, ∃ t ∈ Icc j a, t < s ∧
    0 < det (k * (γ (p-t) - γ (p-s))) v
  rcases four_secants (mul_ne_zero (by norm_num : (-(1/2):ℂ) ≠ 0) nz) hv with z|z|z|z
  · exact ⟨a,⟨by linarith,le_rfl⟩,b,⟨by linarith,ab.le⟩,ab,by rwa [delta _ _ eb]⟩
  · refine ⟨c,⟨by linarith,by linarith⟩,d,⟨by linarith,by linarith⟩,cd,?_⟩
    rw [delta _ _ ed,ec,eb]
    rw [← sq] at z
    convert z using 2
    ring
  · refine ⟨e,⟨by linarith,by linarith⟩,f,⟨by linarith,by linarith⟩,ef,?_⟩
    rw [delta _ _ ef',ee,ed,ec,eb]
    rw [← fourth] at z
    convert z using 2
    ring
  · refine ⟨g,⟨gj.le,by linarith⟩,j,⟨le_rfl,by linarith⟩,gj,?_⟩
    rw [delta _ _ ej,eg,ef',ee,ed,ec,eb]
    rw [← sixth] at z
    convert z using 2
    ring

open Filter Topology

/-- In the other pin case the rotated image of the incoming arm is
the outgoing arm. A sequence T of nearby terminals comes either from
the original arm or its image. After pulling it back, the coefficient
b is 1 or the inverse similarity. A single ordered secant then tests
the limiting direction with both determinant signs indicated below. -/
theorem pin_outgoing_secant {x : ℝ → ℂ} {r : ℝ} {t : ℕ → ℝ}
    {T : ℕ → ℂ} {b e : ℂ}
    (ht : ∀ n, t n ∈ Ioo 0 r) (lim : Tendsto t atTop (𝓝 0))
    (nz : ∀ n, T n ≠ 0) (eq : ∀ n, x (t n) = b * T n)
    (coeff : b = 1 ∨ b = 1-I ∨ b = 1+I)
    (small : Tendsto T atTop (𝓝 0)) (dir : Tendsto (unitDir ∘ T) atTop (𝓝 e))
    (ne : e ≠ 0) :
    ∃ a c, 0 < a ∧ a < c ∧ c < r ∧
      det (((1+I)/2) * (x c - x a)) (((1-I)/2) * e) < 0 ∧
      0 < det (((1-I)/2) * (x c - x a)) (((1+I)/2) * e) := by
  have pos : 0 < det (b*e) (I*e) := by
    have h := normSq_pos.mpr ne
    rw [normSq_apply] at h
    rcases coeff with rfl | rfl | rfl <;> simp [det] <;> linarith
  obtain ⟨a,c,ha,hc,hr,h⟩ := forward_secant ht lim nz eq small dir pos
  refine ⟨a,c,ha,hc,hr,?_⟩
  generalize x c - x a = z at *
  simp [det] at h ⊢
  constructor <;> linarith

end SquarePeg.Exchange
