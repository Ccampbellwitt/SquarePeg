import SquarePeg.RootProjection

/-! Marker balance across the three opposite arcs. The Jordan winding
identities and the geometric identification of half-integer levels with
open segments are paper inputs. Angles below are measured in turns. -/
namespace SquarePeg.ObserverMarker
open Set
open scoped unitInterval

theorem positive_balance {nA nB nC qA qB qC q : ℤ}
    (hn : nA + nB + nC = 0) (hq : qA + qB + qC = q) :
    (1 + nA - qA) + (nB - qB) + (nC - qC) = 1 - q := by
  omega

theorem reverse_balance {nA nB nC qA qB qC q : ℤ}
    (hn : nA + nB + nC = 1) (hq : qA + qB + qC = q) :
    (1 - (nA - qA)) - (nB - qB) - (nC - qC) = q := by
  omega

theorem nonzero_marker {a b c : ℤ} (h : a + b + c = 1) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact .inr (.inr (by omega))
    · exact .inr (.inl hb)
  · exact .inl ha

/-- Different endpoint integers with centered residues give a
half-integer level strictly away from both arc endpoints. -/
theorem level_interior {w : I → ℝ} (hw : Continuous w)
    {i j : ℤ} {r s : ℝ} (hr : -(1/2:ℝ) < r ∧ r < 1/2)
    (hs : -(1/2:ℝ) < s ∧ s < 1/2)
    (start : w 0 = (i:ℝ) + r) (stop : w 1 = (j:ℝ) + s)
    (ne : i ≠ j) :
    ∃ k : ℤ, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧ w t = (k:ℝ) + 1/2 := by
  rcases lt_or_gt_of_ne ne with h | h
  · have h' : (i:ℝ) + 1 ≤ (j:ℝ) := by
      exact_mod_cast (show i + 1 ≤ j by omega)
    have a : w 0 < (i:ℝ) + 1/2 := by rw [start]; linarith [hr.2]
    have b : (i:ℝ) + 1/2 < w 1 := by rw [stop]; linarith [hs.1]
    obtain ⟨t,_,e⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (0:I)) (mem_univ (1:I)) hw.continuousOn
      (show (i:ℝ) + 1/2 ∈ Icc (w 0) (w 1) from ⟨a.le,b.le⟩)
    refine ⟨i,t,?_,?_,e⟩
    · intro ht
      rw [ht] at e
      exact a.ne e
    · intro ht
      rw [ht] at e
      exact b.ne' e
  · have h' : (j:ℝ) + 1 ≤ (i:ℝ) := by
      exact_mod_cast (show j + 1 ≤ i by omega)
    have a : w 1 < (j:ℝ) + 1/2 := by rw [stop]; linarith [hs.2]
    have b : (j:ℝ) + 1/2 < w 0 := by rw [start]; linarith [hr.1]
    obtain ⟨t,_,e⟩ := isPreconnected_univ.intermediate_value
      (mem_univ (1:I)) (mem_univ (0:I)) hw.continuousOn
      (show (j:ℝ) + 1/2 ∈ Icc (w 1) (w 0) from ⟨a.le,b.le⟩)
    refine ⟨j,t,?_,?_,e⟩
    · intro ht
      rw [ht] at e
      exact b.ne' e
    · intro ht
      rw [ht] at e
      exact a.ne e

/-- The marked level can lie on any of the three arcs. The
sum-one hypothesis comes from the positive-exterior or reverse-interior
balance, not merely from the endpoint residues. -/
theorem three_arc_level (wA wB wC : I → ℝ)
    (cA : Continuous wA) (cB : Continuous wB) (cC : Continuous wC)
    {iA jA iB jB iC jC : ℤ}
    (a0 : wA 0 = (iA:ℝ) + 1/4) (a1 : wA 1 = (jA:ℝ) - 1/4)
    (b0 : wB 0 = (iB:ℝ) - 1/8) (b1 : wB 1 = (jB:ℝ) - 1/8)
    (c0 : wC 0 = (iC:ℝ) + 1/8) (c1 : wC 1 = (jC:ℝ) + 1/8)
    (mass : (jA-iA) + (jB-iB) + (jC-iC) = 1) :
    ∃ k : ℤ, ∃ t : I, t ≠ 0 ∧ t ≠ 1 ∧
      (wA t = (k:ℝ) + 1/2 ∨ wB t = (k:ℝ) + 1/2 ∨ wC t = (k:ℝ) + 1/2) := by
  rcases nonzero_marker mass with a | b | c
  · obtain ⟨k,t,h0,h1,e⟩ := level_interior cA (i := iA) (j := jA)
      (r := 1/4) (s := -1/4) (by norm_num) (by norm_num)
      a0 (by simpa [sub_eq_add_neg] using a1) (by omega)
    exact ⟨k,t,h0,h1,.inl e⟩
  · obtain ⟨k,t,h0,h1,e⟩ := level_interior cB (i := iB) (j := jB)
      (r := -1/8) (s := -1/8) (by norm_num) (by norm_num)
      (by simpa [sub_eq_add_neg] using b0) (by simpa [sub_eq_add_neg] using b1)
      (by omega)
    exact ⟨k,t,h0,h1,.inr (.inl e)⟩
  · obtain ⟨k,t,h0,h1,e⟩ := level_interior cC (i := iC) (j := jC)
      (r := 1/8) (s := 1/8) (by norm_num) (by norm_num)
      c0 c1 (by omega)
    exact ⟨k,t,h0,h1,.inr (.inr e)⟩

end SquarePeg.ObserverMarker
