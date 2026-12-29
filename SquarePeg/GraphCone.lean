import Mathlib.Data.Real.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Iterating a slope estimate on successive graph contacts. -/
noncomputable section
namespace SquarePeg.GraphCone

variable {m t v u s h C : ℝ}

/-- A nonpositive height already gives the limiting bound. -/
theorem nonpositive (hm : 0 ≤ m) (ml : m < 1)
    (hv : v ≤ h + m*u) (hs : s = u-t) (hb : s ≤ m*|h|) (hh : h ≤ 0) :
    v ≤ m*t := by
  rw [abs_of_nonpos hh] at hb
  have a : u-t ≤ m*(-h) := hs ▸ hb
  have b : 0 ≤ 1-m^2 := by nlinarith
  linarith only [hv,mul_le_mul_of_nonneg_left a hm,mul_nonpos_of_nonneg_of_nonpos b hh]

private theorem height_bound (hm : 0 ≤ m) (hv : v ≤ h + m*u)
    (hs : s = u-t) (hb : s ≤ m*|h|) (hh : 0 ≤ h) :
    v-m*t ≤ (1+m^2)*h := by
  rw [abs_of_nonneg hh] at hb
  have a : u-t ≤ m*h := hs ▸ hb
  linarith only [hv,mul_le_mul_of_nonneg_left a hm]

theorem initial (hm : 0 ≤ m) (ml : m < 1) (ht : 0 ≤ t)
    (hv : v ≤ h + m*u) (hh : h < t) (hs : s = u-t) (hb : s ≤ m*|h|) :
    v ≤ (1+m+m^2)*t := by
  have a : 0 < 1+m^2 := by positivity
  rcases le_total h 0 with h0|h0
  · linarith only [nonpositive hm ml hv hs hb h0,mul_nonneg a.le ht]
  · linarith only [height_bound hm hv hs hb h0,mul_le_mul_of_nonneg_left hh.le a.le]

/-- The new bound comes from adding two weighted estimates for the excess
over slope m. The second estimate is needed only at positive heights. -/
theorem improve (hm : 0 ≤ m) (ml : m < 1) (ht : 0 ≤ t)
    (hv : v ≤ h + m*u) (hs : s = u-t) (hb : s ≤ m*|h|) (hc : m < C)
    (next : 0 < h → v-s ≤ C*(t-h)) :
    v ≤ (m + (C-m)*(1+m^2)/(1+m^2+(C-m)))*t := by
  have a : 0 < 1+m^2 := by positivity
  have b : 0 < C-m := sub_pos.mpr hc
  have den := add_pos a b
  rw [add_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ den]
  rcases le_or_gt h 0 with h0|h0
  · exact le_trans (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (nonpositive hm ml hv hs hb h0)) den.le)
      (mul_nonneg (mul_nonneg b.le a.le) ht)
  · have l := height_bound hm hv hs hb h0.le
    rw [abs_of_pos h0] at hb
    have r : v-m*t ≤ (C-m)*(t-h) := by linarith only [next h0,hb]
    linarith only [mul_le_mul_of_nonneg_left l b.le,mul_le_mul_of_nonneg_left r a.le]

/-- Coefficient after n improvements. -/
def coeff (m : ℝ) (n : ℕ) : ℝ := m + (1+m^2)/((n : ℝ)+1)

theorem coeff_zero (m : ℝ) : coeff m 0 = 1+m+m^2 := by
  simp [coeff]
  ring

theorem coeff_gt (m : ℝ) (n : ℕ) : m < coeff m n :=
  lt_add_of_pos_right _ (by positivity)

theorem coeff_succ (m : ℝ) (n : ℕ) :
    coeff m (n+1) = m + (coeff m n-m)*(1+m^2)/(1+m^2+(coeff m n-m)) := by
  unfold coeff
  rw [Nat.cast_succ,add_sub_cancel_left]
  congr 1
  have a : 0 < 1+m^2 := by positivity
  have b : 0 < (n : ℝ)+1 := by positivity
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  ring

theorem step (n : ℕ) (hm : 0 ≤ m) (ml : m < 1) (ht : 0 ≤ t)
    (hv : v ≤ h + m*u) (hs : s = u-t) (hb : s ≤ m*|h|)
    (next : 0 < h → v-s ≤ coeff m n*(t-h)) :
    v ≤ coeff m (n+1)*t := by
  rw [coeff_succ]
  exact improve hm ml ht hv hs hb (coeff_gt m n) next

theorem coeff_below {k : ℝ} (hk : m < k) : ∃ n : ℕ, coeff m n < k := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((1+m^2)/(k-m))
  refine ⟨n,?_⟩
  unfold coeff
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ (by positivity)]
  have a := (div_lt_iff₀ (sub_pos.mpr hk)).mp hn
  linarith only [a,hk]

theorem limit_bound (ht : 0 ≤ t) (bounds : ∀ n : ℕ, v ≤ coeff m n*t) :
    v ≤ m*t := by
  rcases ht.eq_or_lt with h0|hp
  · simpa [← h0] using bounds 0
  by_contra! bad
  obtain ⟨n,hn⟩ := coeff_below ((lt_div_iff₀ hp).mpr bad)
  exact (not_lt_of_ge (bounds n)) ((lt_div_iff₀ hp).mp hn)

/-- A relation with a successor at each positive height inherits slope m.
The successor can be chosen separately at each state. -/
theorem closed_bound (hm : 0 ≤ m) (ml : m < 1) {R : ℝ → ℝ → Prop}
    (recur : ∀ t v, R t v → 0 ≤ t ∧ ∃ u h s : ℝ,
      v ≤ h + m*u ∧ h < t ∧ s = u-t ∧ s ≤ m*|h| ∧ (0 < h → R (t-h) (v-s)))
    (state : R t v) : v ≤ m*t := by
  have bounds (n : ℕ) : ∀ t v, R t v → v ≤ coeff m n*t := by
    induction n with
    | zero =>
      intro t v r
      obtain ⟨ht,u,h,s,hv,hh,hs,hb,_⟩ := recur t v r
      rw [coeff_zero]
      exact initial hm ml ht hv hh hs hb
    | succ n ih =>
      intro t v r
      obtain ⟨ht,u,h,s,hv,_,hs,hb,child⟩ := recur t v r
      exact step n hm ml ht hv hs hb fun hp => ih _ _ (child hp)
  exact limit_bound (recur _ _ state).1 fun n => bounds n _ _ state

/-- On a compact cap, maximize height above the line and then minimize
the first coordinate among maximizers. This handles ties in the step
estimate, even at slope one. No lower bound on the step size is needed. -/
theorem compact_bound (hm : 0 ≤ m) (ml : m ≤ 1) {K : Set (ℝ × ℝ)}
    (ck : IsCompact K)
    (advance : ∀ t v, (t,v) ∈ K → 0 < v-m*t →
      (∃ w, v < w ∧ (t,w) ∈ K) ∨
      (∃ u h s : ℝ, v ≤ h+m*u ∧ s = u-t ∧ s ≤ m*|h| ∧ (t-h,v-s) ∈ K))
    (mem : (t,v) ∈ K) : v ≤ m*t := by
  let score : ℝ × ℝ → ℝ := fun z => z.2 - m*z.1
  have cont : Continuous score := continuous_snd.sub (continuous_const.mul continuous_fst)
  obtain ⟨p,hp,top⟩ := ck.exists_isMaxOn ⟨_,mem⟩ cont.continuousOn
  let E := K ∩ {z | score z = score p}
  have ce : IsCompact E := ck.inter_right (isClosed_eq cont continuous_const)
  obtain ⟨⟨a,b⟩,hab,left⟩ := ce.exists_isMinOn ⟨p,hp,rfl⟩ continuous_fst.continuousOn
  have eq : b-m*a = score p := hab.2
  by_contra! bad
  have pos : 0 < b-m*a := by
    rw [eq]
    exact (sub_pos.mpr bad).trans_le (top mem)
  rcases advance a b hab.1 pos with ⟨w,hw,kw⟩ | ⟨u,h,s,hv,hs,hb,kp⟩
  · have lo : w-m*a ≤ score p := top kw
    linarith only [lo,hw,eq]
  · have ph : 0 < h := by
      by_contra! h0
      rw [abs_of_nonpos h0] at hb
      have z : 0 ≤ 1-m^2 := by nlinarith
      have h1 : u-a ≤ m*(-h) := hs ▸ hb
      linarith only [hv,pos,mul_le_mul_of_nonneg_left h1 hm,
        mul_nonpos_of_nonneg_of_nonpos z h0]
    rw [abs_of_pos ph] at hb
    have eq' : score (a-h,b-s) = score p := le_antisymm (top kp) (by
      change score p ≤ b-s-m*(a-h)
      linarith only [eq,hb])
    have lo : a ≤ a-h := left (show (a-h,b-s) ∈ E from ⟨kp,eq'⟩)
    linarith only [lo,ph]

/-- Strict successor form of the compact cap estimate. -/
theorem strict_compact_bound (hm : 0 ≤ m) (ml : m < 1) {K : Set (ℝ × ℝ)}
    (ck : IsCompact K)
    (advance : ∀ t v, (t,v) ∈ K → 0 < v-m*t →
      (∃ w, v < w ∧ (t,w) ∈ K) ∨
      (∃ u h s : ℝ, v ≤ h+m*u ∧ s = u-t ∧ s < m*|h| ∧ (t-h,v-s) ∈ K))
    (mem : (t,v) ∈ K) : v ≤ m*t := by
  refine compact_bound hm ml.le ck ?_ mem
  intro a b hab pos
  rcases advance a b hab pos with up | ⟨u,h,s,hv,hs,hb,kp⟩
  · exact .inl up
  · exact .inr ⟨u,h,s,hv,hs,hb.le,kp⟩

end SquarePeg.GraphCone
