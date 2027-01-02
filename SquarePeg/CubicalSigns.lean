import SquarePeg.CubicalSupport

/-!
# Two signs in one part of a finite partition

A field has no boundary roots, a continuous real test nonzero on the
roots and a finite tag locally constant near each root. The index is
split by the test and the tag. At an end where the sign is forced, the
selected parity is known without enumerating the actual zeros.
-/

noncomputable section
namespace SquarePeg.Cubical
open Filter Set CrossingMask
open scoped unitInterval Topology

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Restrict a mask to one tag. -/
def cell {X : Type*} (T : X → κ) (k : κ) (W : X → Bit) (x : X) : Bit :=
  if T x = k then W x else 0

theorem sum_cells (F : Domain ι → ι → ℝ) (T : Domain ι → κ) (W : Domain ι → Bit)
    (n : ℕ) :
    ∑ k, index F (cell T k W) n = index F W n := by
  unfold index
  rw [← box_sum]
  simp [cell,ite_mul]

omit [DecidableEq κ] in
/-- Two different sums must differ on a common fixed tag along an
unbounded set of mesh sizes. -/
theorem different_cell {u v : κ → ℕ → Bit}
    (h : ∃ᶠ n : ℕ in atTop, (∑ k, u k n) ≠ ∑ k, v k n) :
    ∃ k, ∃ᶠ n : ℕ in atTop, u k n ≠ v k n := by
  by_contra hn
  push_neg at hn
  have he : ∀ᶠ n : ℕ in atTop, ∀ k, u k n = v k n := by
    rw [eventually_all]
    intro k
    by_contra hne
    exact hn k (not_eventually.mp hne)
  obtain ⟨n,hn',he'⟩ := (h.and_eventually he).exists
  exact hn' (Finset.sum_congr rfl (fun i _ => he' i))

abbrev TimeBox (ι : Type*) := I × Domain ι

/-- Input hypotheses on one ordering of the reference equations. -/
structure Family (ι κ : Type*) where
  field : TimeBox ι → ι → ℝ
  score : TimeBox ι → ℝ
  tag : TimeBox ι → κ
  cont : Continuous field
  contScore : Continuous score
  strict : ∀ t, Strict (fun x => field (t,x))
  clear : ∀ p, field p = 0 → score p ≠ 0
  stable : ∀ p, field p = 0 → ∀ᶠ y in 𝓝 p, tag y = tag p

namespace Family

def positive (A : Family ι κ) (p : TimeBox ι) : Bit :=
  if 0 < A.score p then 1 else 0

def total (A : Family ι κ) (k : κ) (n : ℕ) : Bit :=
  index (fun x => A.field (0,x)) (cell (fun x => A.tag (0,x)) k (fun _ => 1)) n

def plus (A : Family ι κ) (k : κ) (n : ℕ) : Bit :=
  index (fun x => A.field (0,x)) (cell (fun x => A.tag (0,x)) k (fun x => A.positive (0,x))) n

def minus (A : Family ι κ) (k : κ) (n : ℕ) : Bit :=
  index (fun x => A.field (0,x))
    (cell (fun x => A.tag (0,x)) k (fun x => 1-A.positive (0,x))) n

variable (A : Family ι κ)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem locally_positive (p : TimeBox ι) (h : A.field p = 0) :
    ∀ᶠ y in 𝓝 p, A.positive y = A.positive p := by
  rcases lt_or_gt_of_ne (A.clear p h) with hv|hv
  · filter_upwards [(A.contScore.tendsto p).eventually (eventually_lt_nhds hv)] with y hy
    simp only [positive,hv.asymm,hy.asymm,if_false]
  · filter_upwards [(A.contScore.tendsto p).eventually (eventually_gt_nhds hv)] with y hy
    simp only [positive,hv,hy,if_true]

omit [Fintype κ] in
theorem minus_eq (k : κ) (n : ℕ) : A.minus k n = A.total k n - A.plus k n := by
  unfold minus total plus
  rw [← index_sub]
  congr 1
  funext x
  unfold cell
  split <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem interior (z) (hz : A.field z = 0) : Interior z.2 :=
  (A.strict z.1).interior hz

/-- A forced sign at the last time determines the total selected
parity at the first time, without a boundary condition on the score. -/
theorem end_value (b : Bit) (hb : b = 0 ∨ b = 1)
    (hs : ∀ x, A.field (1,x) = 0 → A.positive (1,x) = b) :
    ∀ᶠ n : ℕ in atTop, (∑ k, A.plus k n) = b := by
  have h₁ : Continuous (fun x => A.field (1,x)) :=
    A.cont.comp (continuous_const.prodMk continuous_id)
  have h₂ (x) (hx : A.field (1,x) = 0) : ∀ᶠ y in 𝓝 x, A.positive (1,y) = b := by
    rw [← hs x hx]
    exact ((continuous_const.prodMk continuous_id).tendsto x).eventually
      (A.locally_positive (1,x) hx)
  have he := index_local h₁ (W := fun x => A.positive (1,x)) (V := fun _ => b) h₂
  have hh := index_homotopy A.cont A.locally_positive (fun z hz _ => A.interior z hz)
  filter_upwards [hh,he,eventually_gt_atTop (0:ℕ)] with n h hg hn
  unfold plus
  rw [sum_cells,h,hg]
  rcases hb with rfl|rfl
  · exact index_zero _ _
  · exact index_one (A.strict 1) hn

def positiveRoots (k : κ) : Set (TimeBox ι) :=
  {p | A.field p = 0 ∧ A.tag p = k ∧ 0 < A.score p}

def negativeRoots (k : κ) : Set (TimeBox ι) :=
  {p | A.field p = 0 ∧ A.tag p = k ∧ A.score p < 0}

omit [Fintype κ] in
theorem plus_crossing (k : κ) (h : ∃ᶠ n in atTop, A.plus k n ≠ 0) :
    Crosses (A.positiveRoots k) := by
  let M := cell A.tag k A.positive
  have hm (z) (hz : A.field z = 0) : ∀ᶠ y in 𝓝 z, M y = M z := by
    filter_upwards [A.stable z hz,A.locally_positive z hz] with y ht hp
    simp only [M,cell,ht,hp]
  have he : A.positiveRoots k = {p | A.field p = 0 ∧ M p ≠ 0} := by
    ext p
    by_cases ht : A.tag p = k <;> by_cases hs : 0 < A.score p <;>
      simp [positiveRoots,M,cell,positive,ht,hs]
  rw [he]
  exact index_crossing A.cont hm (fun z hz _ => A.interior z hz) h

omit [Fintype κ] in
theorem minus_crossing (k : κ) (h : ∃ᶠ n in atTop, A.minus k n ≠ 0) :
    Crosses (A.negativeRoots k) := by
  let M := cell A.tag k (fun p => 1-A.positive p)
  have hm (z) (hz : A.field z = 0) : ∀ᶠ y in 𝓝 z, M y = M z := by
    filter_upwards [A.stable z hz,A.locally_positive z hz] with y ht hp
    simp only [M,cell,ht,hp]
  have he : A.negativeRoots k = {p | A.field p = 0 ∧ M p ≠ 0} := by
    ext p
    by_cases hp : A.field p = 0
    · rcases lt_or_gt_of_ne (A.clear p hp) with hs|hs <;>
        by_cases ht : A.tag p = k <;>
          simp [negativeRoots,M,cell,positive,ht,hs,hs.asymm]
    simp [negativeRoots,hp]
  rw [he]
  exact index_crossing A.cont hm (fun z hz _ => A.interior z hz) h

private theorem frequent_left_or_right {u v : ℕ → Bit}
    (h : ∃ᶠ n in atTop, u n ≠ v n) :
    (∃ᶠ n in atTop, u n ≠ 0) ∨ ∃ᶠ n in atTop, v n ≠ 0 := by
  apply frequently_or_distrib.mp
  apply h.mono
  intro n hn
  by_cases hu : u n = 0
  · exact .inr (fun hv => hn (hu.trans hv.symm))
  exact .inl hu

/-- The signs may occur in different orderings. They are guaranteed
to occur over one and the same tag, each on a connected crossing. -/
theorem paired_by_sums (B : Family ι κ)
    (hd : ∃ᶠ n : ℕ in atTop, (∑ k, A.plus k n) ≠ ∑ k, B.plus k n)
    (eq : ∀ k, ∀ᶠ n : ℕ in atTop, A.total k n = B.total k n) :
    ∃ k, (Crosses (A.positiveRoots k) ∨ Crosses (B.positiveRoots k)) ∧
      (Crosses (A.negativeRoots k) ∨ Crosses (B.negativeRoots k)) := by
  obtain ⟨k,hk⟩ := different_cell hd
  have hm : ∃ᶠ n : ℕ in atTop, A.minus k n ≠ B.minus k n := by
    apply (hk.and_eventually (eq k)).mono
    intro n hn
    rw [minus_eq,minus_eq,hn.2]
    exact fun h => hn.1 (sub_right_inj.mp h)
  exact ⟨k,(frequent_left_or_right hk).imp (A.plus_crossing k) (B.plus_crossing k),
    (frequent_left_or_right hm).imp (A.minus_crossing k) (B.minus_crossing k)⟩

theorem paired_signs (B : Family ι κ)
    (ha : ∀ x, A.field (1,x) = 0 → 0 < A.score (1,x))
    (hb : ∀ x, B.field (1,x) = 0 → B.score (1,x) < 0)
    (eq : ∀ k, ∀ᶠ n : ℕ in atTop, A.total k n = B.total k n) :
    ∃ k, (Crosses (A.positiveRoots k) ∨ Crosses (B.positiveRoots k)) ∧
      (Crosses (A.negativeRoots k) ∨ Crosses (B.negativeRoots k)) := by
  have h₁ := A.end_value 1 (.inr rfl) (fun x hx => if_pos (ha x hx))
  have h₂ := B.end_value 0 (.inl rfl) (fun x hx => if_neg (hb x hx).asymm)
  have hd : ∃ᶠ n : ℕ in atTop, (∑ k, A.plus k n) ≠ ∑ k, B.plus k n := by
    apply Eventually.frequently
    filter_upwards [h₁,h₂] with n h₁ h₂
    rw [h₁,h₂]
    exact one_ne_zero
  exact A.paired_by_sums B hd eq

end Family
end SquarePeg.Cubical
