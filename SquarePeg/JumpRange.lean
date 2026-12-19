import SquarePeg.JumpPair
import Mathlib.Data.Real.Archimedean

/-!
# A discrete jump forces a connected crossing of real levels

The exterior reading is rounded only on the short comparison.
The companion reading is integral over all contacts in the
deformation. Their difference does not vanish at a contact.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Filter Topology

variable {X T : Type*} [MetricSpace X] [MetricSpace T] {δ : ℝ}

def near (a : ℝ) : ℤ := ⌊a+1/2⌋

theorem near_eq {a : ℝ} {j : ℤ} (d : δ < 1/2) (h : |a-j| < δ) : near a = j := by
  rw [near,Int.floor_eq_iff]
  obtain ⟨l,r⟩ := abs_lt.mp h
  constructor <;> linarith

theorem near_cont {s : Set X} {f : X → ℝ} (hf : ContinuousOn f s) (d : δ < 1/2)
    (ok : ∀ x ∈ s, ∃ j : ℤ, |f x-j| < δ) : ContinuousOn (fun x => near (f x)) s := by
  intro x hx
  obtain ⟨j,hj⟩ := ok x hx
  apply (continuousWithinAt_const (b := j)).congr_of_eventuallyEq
  · have h := (hf x hx).sub (continuousWithinAt_const (b := (j:ℝ)))
    filter_upwards [h.abs.eventually (gt_mem_nhds hj)] with y hy
    exact near_eq d hy
  exact near_eq d hj

omit [MetricSpace X] in
theorem near_int {s : Set X} {f : X → ℝ} (m : ∀ x ∈ s, ∃ j : ℤ, f x = j)
    (x : X) (hx : x ∈ s) : (near (f x) : ℝ) = f x := by
  obtain ⟨j,e⟩ := m x hx
  rw [near_eq (j := j) (δ := 1/4) (by norm_num) (by rw [e]; norm_num),e]

omit [MetricSpace X] in
theorem near_hit {x : X} {f : X → ℝ} {s : Set X}
    (d : δ < 1/2) (ok : ∀ x ∈ s, ∃ j : ℤ, |f x-j| < δ) (hx : x ∈ s) :
    |f x - near (f x)| < δ := by
  obtain ⟨j,hj⟩ := ok x hx
  rwa [near_eq d hj]

variable {R F M : T × X → ℝ} {s t : T}

/-- F and M are read on their respective closed sectors. The comparison
has small angular error on the first sector, and M is integral on its
whole sector. The fourth condition at contacts is used on the full disk. -/
structure Reading (R F M : T × X → ℝ) (s : T) (δ : ℝ) : Prop where
  size : 0 < δ
  small : δ < 1/2
  cont : Continuous R
  first : ContinuousOn F {y | R y ≤ 0}
  second : ContinuousOn M {y | 0 ≤ R y}
  integer : ∀ y, 0 ≤ R y → ∃ j : ℤ, M y = j
  away : ∀ y, R y = 0 → F y - M y ≠ 0
  close : ∀ x, R (s,x) ≤ 0 → ∃ j : ℤ, |F (s,x) - j| < δ
  span : ∀ x, R (s,x) = 0 → -δ < F (s,x) - M (s,x) ∧ F (s,x) - M (s,x) < 1

namespace Reading
variable (h : Reading R F M s δ)
include h

theorem data : Data (fun x => R (s,x)) (fun x => near (F (s,x))) (fun x => near (M (s,x))) := by
  have c : Continuous (fun x : X => (s,x)) := continuous_const.prodMk continuous_id
  refine ⟨h.cont.comp c,near_cont (h.first.comp c.continuousOn (fun _ e => e)) h.small h.close,
    near_cont (h.second.comp c.continuousOn (fun _ e => e)) h.small ?_,?_⟩
  · intro x hx
    obtain ⟨j,e⟩ := h.integer (s,x) hx
    exact ⟨j,by rw [e,sub_self,abs_zero]; exact h.size⟩
  intro x hx
  have a := abs_lt.mp (near_hit (x := x) (s := {x | R (s,x) ≤ 0}) (f := fun x => F (s,x))
    h.small h.close hx.le)
  have e := near_int (f := M) (s := {y | 0 ≤ R y}) h.integer (s,x) hx.ge
  have b := h.span x hx
  have l : (near (M (s,x)):ℝ) - 1 < near (F (s,x)) := by linarith [a.2,b.1,h.small]
  have u : (near (F (s,x)):ℝ) < (near (M (s,x)):ℝ) + 2 := by linarith [a.1,b.2,h.small]
  have l' : near (M (s,x)) - 1 < near (F (s,x)) := by exact_mod_cast l
  have u' : near (F (s,x)) < near (M (s,x)) + 2 := by exact_mod_cast u
  omega

theorem fixed {S : Set (T × X)} (c : IsConnected S) (z : ∀ y ∈ S, R y = 0)
    {p : T × X} (hp : p ∈ S) (hm : near (M p) = 0) (pf : 0 < F p) :
    ∀ y ∈ S, M y = 0 ∧ 0 < F y := by
  have cm : ContinuousOn M S := h.second.mono (fun y hy => (z y hy).ge)
  have cf : ContinuousOn F S := h.first.mono (fun y hy => (z y hy).le)
  have cn : ContinuousOn (fun y => near (M y)) S := by
    apply near_cont cm h.small
    intro y hy
    obtain ⟨j,e⟩ := h.integer y (z y hy).ge
    exact ⟨j,by rw [e,sub_self,abs_zero]; exact h.size⟩
  have zero (y) (hy : y ∈ S) : M y = 0 := by
    have eq : near (M y) = near (M p) := c.isPreconnected.constant cn hy hp
    rw [← near_int (f := M) (s := {y | 0 ≤ R y}) h.integer y (z y hy).ge,eq,hm,Int.cast_zero]
  intro y hy
  refine ⟨zero y hy,?_⟩
  by_contra! e
  obtain ⟨x,hx,eq⟩ := c.isPreconnected.intermediate_value hy hp cf
    (show (0:ℝ) ∈ Icc (F y) (F p) from ⟨e,pf.le⟩)
  exact h.away x (z x hx) (by rw [eq,zero x hx,sub_zero])

end Reading
end SquarePeg.SidePasting
