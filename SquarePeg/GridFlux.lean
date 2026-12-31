import SquarePeg.NormalPhase

/-!
# Discrete flux across a masked cube

A weight may change across a forward face only when that face has
zero circulation. The weighted curl is then divergence free.
-/

noncomputable section
namespace SquarePeg.Grid
open Finset

abbrev Array := ℕ → ℕ → ℕ → ℝ

def d₁ (a : Array) : Array := fun i j k => a (i+1) j k - a i j k
def d₂ (a : Array) : Array := fun i j k => a i (j+1) k - a i j k
def d₃ (a : Array) : Array := fun i j k => a i j (k+1) - a i j k

def curl₁ (_u v w : Array) : Array := fun i j k => d₂ w i j k - d₃ v i j k
def curl₂ (u _v w : Array) : Array := fun i j k => d₃ u i j k - d₁ w i j k
def curl₃ (u v _w : Array) : Array := fun i j k => d₁ v i j k - d₂ u i j k

theorem div_curl (u v w : Array) (i j k : ℕ) :
    d₁ (curl₁ u v w) i j k + d₂ (curl₂ u v w) i j k + d₃ (curl₃ u v w) i j k = 0 := by
  simp only [d₁, d₂, d₃, curl₁, curl₂, curl₃]
  ring

private theorem sum_d₂ (N i : ℕ) (a : Array) :
    (∑ j ∈ range N, ∑ k ∈ range N, d₂ a i j k) =
      ∑ k ∈ range N, (a i N k - a i 0 k) := by
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_range_sub (fun j => a i j k) N

private theorem sum_d₃ (N i : ℕ) (a : Array) :
    (∑ j ∈ range N, ∑ k ∈ range N, d₃ a i j k) =
      ∑ j ∈ range N, (a i j N - a i j 0) :=
  sum_congr rfl fun j _ => sum_range_sub (a i j) N

/-- The first component sums to circulation along the four outer edges. -/
theorem face_sum (N i : ℕ) (u v w : Array) :
    (∑ j ∈ range N, ∑ k ∈ range N, curl₁ u v w i j k) =
      (∑ k ∈ range N, (w i N k - w i 0 k)) - ∑ j ∈ range N, (v i j N - v i j 0) := by
  rw [← sum_d₂ N i w, ← sum_d₃ N i v]
  simp only [curl₁, sum_sub_distrib]

/-- Flux is preserved when only the weighted side fluxes vanish. -/
theorem masked_flux_weighted {N : ℕ} {P u v w : Array}
    (h₁ : ∀ i j k, i < N → j < N → k < N → curl₁ u v w (i+1) j k ≠ 0 →
      P (i+1) j k = P i j k)
    (h₂ : ∀ i j k, i < N → j < N → k < N → curl₂ u v w i (j+1) k ≠ 0 →
      P i (j+1) k = P i j k)
    (h₃ : ∀ i j k, i < N → j < N → k < N → curl₃ u v w i j (k+1) ≠ 0 →
      P i j (k+1) = P i j k)
    (h₂₀ : ∀ i k, i < N → k < N → P i 0 k * curl₂ u v w i 0 k = 0)
    (h₂N : ∀ i k, i < N → k < N → P i N k * curl₂ u v w i N k = 0)
    (h₃₀ : ∀ i j, i < N → j < N → P i j 0 * curl₃ u v w i j 0 = 0)
    (h₃N : ∀ i j, i < N → j < N → P i j N * curl₃ u v w i j N = 0) :
    (∑ j ∈ range N, ∑ k ∈ range N, P 0 j k * curl₁ u v w 0 j k) =
      ∑ j ∈ range N, ∑ k ∈ range N, P N j k * curl₁ u v w N j k := by
  let A : Array := fun i j k => P i j k * curl₁ u v w i j k
  let B : Array := fun i j k => P i j k * curl₂ u v w i j k
  let C : Array := fun i j k => P i j k * curl₃ u v w i j k
  let flux := fun i => ∑ j ∈ range N, ∑ k ∈ range N, A i j k
  have step (i : ℕ) (hi : i < N) : flux (i+1) - flux i = 0 := by
    have cell (j k : ℕ) (hj : j < N) (hk : k < N) :
        d₁ A i j k + d₂ B i j k + d₃ C i j k = 0 := by
      have product {p q x : ℝ} (h : x ≠ 0 → p = q) : p*x = q*x := by
        by_cases hx : x = 0
        · simp [hx]
        · rw [h hx]
      unfold d₁ d₂ d₃ A B C
      rw [product (h₁ i j k hi hj hk), product (h₂ i j k hi hj hk),
        product (h₃ i j k hi hj hk)]
      have h := congrArg (P i j k * ·) (div_curl u v w i j k)
      simpa only [d₁, d₂, d₃, mul_add, mul_sub, mul_zero] using h
    have whole : (∑ j ∈ range N, ∑ k ∈ range N,
        (d₁ A i j k + d₂ B i j k + d₃ C i j k)) = 0 :=
      sum_eq_zero fun j hj => sum_eq_zero fun k hk =>
        cell j k (mem_range.mp hj) (mem_range.mp hk)
    have b : (∑ k ∈ range N, (B i N k - B i 0 k)) = 0 := by
      apply sum_eq_zero
      intro k hk
      simp [B, h₂N i k hi (mem_range.mp hk), h₂₀ i k hi (mem_range.mp hk)]
    have c : (∑ j ∈ range N, (C i j N - C i j 0)) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [C, h₃N i j hi (mem_range.mp hj), h₃₀ i j hi (mem_range.mp hj)]
    simp only [sum_add_distrib, sum_d₂, sum_d₃, b, c, add_zero] at whole
    simpa only [flux, d₁, sum_sub_distrib] using whole
  have h := sum_range_sub flux N
  rw [sum_eq_zero (fun i hi => step i (mem_range.mp hi))] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- Flux is preserved between opposite faces, even after localizing by P. -/
theorem masked_flux {N : ℕ} {P u v w : Array}
    (h₁ : ∀ i j k, i < N → j < N → k < N → curl₁ u v w (i+1) j k ≠ 0 →
      P (i+1) j k = P i j k)
    (h₂ : ∀ i j k, i < N → j < N → k < N → curl₂ u v w i (j+1) k ≠ 0 →
      P i (j+1) k = P i j k)
    (h₃ : ∀ i j k, i < N → j < N → k < N → curl₃ u v w i j (k+1) ≠ 0 →
      P i j (k+1) = P i j k)
    (h₂₀ : ∀ i k, i < N → k < N → curl₂ u v w i 0 k = 0)
    (h₂N : ∀ i k, i < N → k < N → curl₂ u v w i N k = 0)
    (h₃₀ : ∀ i j, i < N → j < N → curl₃ u v w i j 0 = 0)
    (h₃N : ∀ i j, i < N → j < N → curl₃ u v w i j N = 0) :
    (∑ j ∈ range N, ∑ k ∈ range N, P 0 j k * curl₁ u v w 0 j k) =
      ∑ j ∈ range N, ∑ k ∈ range N, P N j k * curl₁ u v w N j k := by
  exact masked_flux_weighted h₁ h₂ h₃
    (fun i k hi hk => by rw [h₂₀ i k hi hk,mul_zero])
    (fun i k hi hk => by rw [h₂N i k hi hk,mul_zero])
    (fun i j hi hj => by rw [h₃₀ i j hi hj,mul_zero])
    (fun i j hi hj => by rw [h₃N i j hi hj,mul_zero])

end SquarePeg.Grid
