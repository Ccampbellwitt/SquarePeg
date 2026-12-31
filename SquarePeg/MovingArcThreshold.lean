import SquarePeg.RayLadder

/-! Conditional threshold classification for moving opposite-arc
fibers. The genuine moving Jordan winding comparison is a paper
hypothesis. -/
namespace SquarePeg.MovingArcThreshold

def NoWide (a b : ℤ) : Prop :=
  (∀ l : ℤ, l≠0 → (1-2*l≤2*a-1 ↔ 1-2*l≤2*b)) ∧
  (∀ j : ℤ, j≠0 → (2*j≤2*a-1 ↔ 2*j≤2*b))

/-- No changed threshold of nonzero complementary winding is
possible exactly for (q_I,q_E)=(0,0) or (1,0). -/
theorem noWide_iff {a b : ℤ} :
    NoWide a b ↔ b=0 ∧ (a=0 ∨ a=1) := by
  constructor
  · intro h
    have hb : b=0 := by
      by_contra nz
      have e := h.2 b nz
      have f := h.1 (-b) (neg_ne_zero.mpr nz)
      omega
    subst b
    have e := h.1 1 (by decide)
    have f := h.2 1 (by decide)
    omega
  · rintro ⟨rfl,ha|ha⟩
    · subst a
      constructor <;> intro j hj <;> omega
    · subst a
      constructor <;> intro j hj <;> omega

/-- If all three coordinates evade every wide threshold, the
exterior vector is zero and the interior vector is one-hot. -/
theorem exceptional {ai bi ci ae be ce : ℤ} (sum : ai+bi+ci=1)
    (ha : NoWide ai ae) (hb : NoWide bi be) (hc : NoWide ci ce) :
    ae=0 ∧ be=0 ∧ ce=0 ∧
    ((ai=1 ∧ bi=0 ∧ ci=0) ∨ (ai=0 ∧ bi=1 ∧ ci=0) ∨
      (ai=0 ∧ bi=0 ∧ ci=1)) := by
  have a := noWide_iff.mp ha
  have b := noWide_iff.mp hb
  have c := noWide_iff.mp hc
  omega


/-- The selected even threshold at a new N-hit has the exact
prediction-winding cutoff stated in the paper transfer. -/
theorem transported_N {p q j : ℤ} (hp : 0 ≤ p ∧ p ≤ 1) :
    2*j ≤ 2*q-p ↔ j+p ≤ q := by
  omega

theorem transported_L {p q j : ℤ} (hp : 0 ≤ p ∧ p ≤ 1) :
    2*j ≤ p-2*q ↔ q ≤ -j := by
  omega

/-- Conditional signed mass bookkeeping. The hypotheses are the
periodic cancellation and complementary-interval actual scalar
degree identities; no geometric degree theorem is assumed here. -/
theorem sign_dichotomy
    {M N a b c d e τ : ℤ}
    (total : M+N=0) (short : a+b=τ)
    (dir : e=1 ∨ e= -1) (mass : τ=1 ∨ τ= -1)
    (pos : c=e*M-a) (neg : d=e*N-b) :
    (a*c+b*d)%2=(M-1)%2 ∧
    (a*d+b*c)%2=M%2 := by
  have hN : N = -M := by omega
  have ht : τ^2=1 := by
    rcases mass with rfl | rfl <;> norm_num
  obtain ⟨k, hk⟩ : ∃ k : ℤ, e*τ=1+2*k := by
    rcases dir with rfl | rfl <;> rcases mass with rfl | rfl
    · exact ⟨0, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hd : a-b=τ-2*b := by omega
  have hsq : a^2+b^2=1-2*(a*b) := by
    calc
      a^2+b^2 = (a+b)^2-2*(a*b) := by ring
      _ = _ := by rw [short, ht]
  have hs : a*c+b*d = M-1+2*(k*M-e*M*b+a*b) := by
    rw [pos, neg, hN]
    calc
      a*(e*M-a)+b*(e*(-M)-b) =
          e*M*(a-b)-(a^2+b^2) := by ring
      _ = e*M*(τ-2*b)-(1-2*(a*b)) := by rw [hd,hsq]
      _ = (e*τ)*M-2*(e*M*b)-1+2*(a*b) := by ring
      _ = _ := by rw [hk]; ring
  have hn : c+d = -τ := by
    rw [pos,neg,hN]
    calc
      e*M-a+(e*(-M)-b) = -(a+b) := by ring
      _ = -τ := by rw [short]
  have hsum : (a*c+b*d)+(a*d+b*c) = -1 := by
    calc
      _ = (a+b)*(c+d) := by ring
      _ = τ*(-τ) := by rw [short,hn]
      _ = -(τ^2) := by ring
      _ = -1 := by rw [ht]
  have ho : a*d+b*c = -M-2*(k*M-e*M*b+a*b) := by omega
  constructor
  · rw [hs]
    omega
  · rw [ho]
    omega

end SquarePeg.MovingArcThreshold
