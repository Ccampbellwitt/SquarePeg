import Mathlib.Data.Finset.Max
import SquarePeg.PassageTransfer

namespace SquarePeg.RelativeCaps

/-- Ordered endpoint block pairs, with parallel copies and loops removed. -/
def Noncrossing (E : Finset (ℕ × ℕ)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e.1 < f.1 → f.1 < e.2 → e.2 ≤ f.2 → e.2 = f.2

/-- Split along a chord from the first block, or remove that block when
its only possible neighbors are the next and last blocks. -/
theorem pair_count (n : ℕ) (a : ℕ) (E : Finset (ℕ × ℕ))
    (bounds : ∀ e ∈ E, a ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ a+n)
    (nc : Noncrossing E) : E.card ≤ 2*n-1 := by
  induction n using Nat.strong_induction_on generalizing a E with
  | h n ih =>
    by_cases small : n ≤ 1
    · by_cases hn : n = 0
      · have hem : E = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro e he
          have := bounds e he
          omega
        simp [hem]
      · have sub : E ⊆ {(a,a+1)} := by
          rintro ⟨x,y⟩ hxy
          have := bounds _ hxy
          simp at this ⊢
          omega
        have := Finset.card_le_card sub
        simp at this
        omega
    by_cases diag : ∃ j, (a,j) ∈ E ∧ a+1 < j ∧ j < a+n
    · obtain ⟨z,hz,hlz,hhz⟩ := diag
      let D := (E.image Prod.snd).filter (fun y => (a,y) ∈ E ∧ a+1 < y ∧ y < a+n)
      have hd : D.Nonempty := ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(a,z),hz,rfl⟩,hz,hlz,hhz⟩⟩
      let j := D.max' hd
      obtain ⟨hj,hlo,hhi⟩ := (Finset.mem_filter.mp (D.max'_mem hd)).2
      let L := E.filter (fun e => e.2 ≤ j)
      let R := E.filter (fun e => j ≤ e.1)
      have left : L ⊆ E := Finset.filter_subset _ _
      have right : R ⊆ E := Finset.filter_subset _ _
      have hl := ih (j-a) (by omega) a L (by
        intro e he
        have := bounds e (left he)
        have hh := (Finset.mem_filter.mp he).2
        omega) (fun e he f hf => nc e (left he) f (left hf))
      have hr := ih (a+n-j) (by omega) j R (by
        intro e he
        have := bounds e (right he)
        have hh := (Finset.mem_filter.mp he).2
        omega) (fun e he f hf => nc e (right he) f (right hf))
      have sub : E ⊆ insert (a,a+n) (L ∪ R) := by
        rintro ⟨x,y⟩ hxy
        have h := bounds _ hxy
        have c := nc _ hj _ hxy
        have d : x = a → y < a+n → j < y → False := by
          intro hx hy hyj
          subst x
          exact (not_le.mpr hyj) (Finset.le_max' D y (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨(a,y),hxy,rfl⟩,hxy,by omega,hy⟩))
        change a < x → x < j → j ≤ y → j = y at c
        simp [L,R,hxy] at h ⊢
        by_cases h₁ : x = a
        · by_cases h₂ : y < a+n
          · have hnot : ¬ j < y := d h₁ h₂
            omega
          · omega
        · by_cases h₂ : x < j
          · by_cases h₃ : j ≤ y
            · have := c (by omega) h₂ h₃
              omega
            · omega
          · omega
      have h1 := Finset.card_le_card sub
      have h2 := Finset.card_insert_le (a,a+n) (L ∪ R)
      have h3 := Finset.card_union_le L R
      omega
    · let R := E.filter (fun e => a+1 ≤ e.1)
      have right : R ⊆ E := Finset.filter_subset _ _
      have hr := ih (n-1) (by omega) (a+1) R (by
        intro e he
        have := bounds e (right he)
        have hh := (Finset.mem_filter.mp he).2
        omega) (fun e he f hf => nc e (right he) f (right hf))
      have sub : E ⊆ insert (a,a+n) (insert (a,a+1) R) := by
        rintro ⟨x,y⟩ hxy
        have h := bounds _ hxy
        have d : x = a → a+1 < y → y < a+n → False := by
          intro hx hy hy'
          subst x
          exact diag ⟨y,hxy,hy,hy'⟩
        simp [R,hxy] at h ⊢
        by_cases h₁ : x = a
        · by_cases h₂ : a+1 < y
          · have hnot : ¬ y < a+n := d h₁ h₂
            omega
          · omega
        · omega
      have h1 := Finset.card_le_card sub
      have h2 := Finset.card_insert_le (a,a+n) (insert (a,a+1) R)
      have h3 := Finset.card_insert_le (a,a+1) R
      omega

end SquarePeg.RelativeCaps

namespace SquarePeg.RelativeCaps

/-- On the chosen center all high starts can use the same polynomial floor. -/
theorem common_floor (W d : ℝ) (hw : 1 < W) (hd : 1 < W*d) :
    0 < 1/W^3 ∧ 1/W^3 < 1/W ∧ 1/W < d := by
  have hp : 0 < W := by linarith
  have hsq : 1 < W^2 := by nlinarith
  have hcube : W < W^3 := by nlinarith [mul_lt_mul_of_pos_right hsq hp]
  exact ⟨one_div_pos.mpr (by linarith), one_div_lt_one_div_of_lt hp hcube,
    (div_lt_iff₀ hp).mpr (by linarith)⟩

/-- Two stops strictly inside a slot or on its inner stopping walls
remain disjoint from every stop in the next slot. -/
theorem separate_stops (m p x y s t u v : ℝ)
    (h : 1 ≤ m) (hp : 0 < p) (gap : x+12*p*m ≤ y)
    (hs : |s-x| ≤ p) (ht : |t-y| ≤ p)
    (hu : |u-s| ≤ 4*p*m) (hv : |v-t| ≤ 4*p*m) :
    u < v := by
  nlinarith [(abs_le.mp hs).2, (abs_le.mp ht).1,
    (abs_le.mp hu).2, (abs_le.mp hv).1, mul_le_mul_of_nonneg_left h hp.le]

/-- Parallel pairs and loop pairs may be marked by their direction. -/
theorem paired_budget (m B V E : ℕ) (hb : B = m^3)
    (hv : V ≤ 13*B^3) (he : E ≤ 2*V) :
    2*(E+V)*m ≤ 78*m^10 := by
  have h : 2*(E+V) ≤ 78*B^3 := by omega
  calc
    _ ≤ 78*B^3*m := Nat.mul_le_mul_right _ h
    _ = _ := by rw [hb]; ring

end SquarePeg.RelativeCaps
