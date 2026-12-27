import SquarePeg.CutApplication

/-!
# Simultaneous disjoint cuts at all integer levels

Relative to the center's label, every threshold between the two marks
forces a genuine prediction in the open unit disk. The open minimizing
chords for different thresholds are disjoint. For one threshold,
minimizing chords which meet in their interiors are identical.
-/

noncomputable section
namespace SquarePeg.CutFamily
open Set Real Encounter SidePasting Mirror Transport AlignedIncidence
  PredictionCrossing SheetSeparation DiskLabels CutApplication

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}
  {j l : ℤ} {X Y Z U V : ℂ}

theorem inside_swap (h : Inside X Y Z) : Inside Y X Z := by
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨1-t,⟨by linarith [ht.2],by linarith [ht.1]⟩,?_⟩
  push_cast
  ring

/-- The nearest endpoint in its class is strictly nearest to every
interior point, even if the original minimum has ties. -/
theorem strict_nearest (h : Inside X Y Z) (hx : ‖Y-X‖ ≤ ‖U-X‖)
    (hz : ‖Z-U‖ ≤ ‖Z-Y‖) : Y = U := by
  obtain ⟨t,ht,rfl⟩ := h
  have e : ‖X + (t:ℂ) * (Y-X) - U‖ ^ 2 - ‖X + (t:ℂ) * (Y-X) - Y‖ ^ 2 =
      (1-t) * (‖U-X‖^2 - ‖Y-X‖^2) + t * ‖Y-U‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.sub_re,Complex.sub_im]
    ring
  have h₁ := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have h₂ := sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  by_contra ne
  have hn : 0 < ‖Y-U‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  exact (not_le.mpr (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) h₁)
    (mul_pos ht.1 (pow_pos hn 2)))) (e.ge.trans h₂)

private theorem shorter {r t : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hrt : r < t)
    (e : X + (r:ℂ) * (Y-X) = X + (t:ℂ) * (V-X)) :
    Inside X Y V := by
  refine ⟨r / t,⟨div_pos hr.1 ht.1,(div_lt_one ht.1).mpr hrt⟩,?_⟩
  rw [Complex.ofReal_div]
  have h : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  field_simp
  linear_combination -e

theorem same_ray {G : Set ℂ} (hY : Y ∈ G) (hV : V ∈ G)
    (cy : ∀ W, Inside X Y W → W ∉ G) (cv : ∀ W, Inside X V W → W ∉ G)
    (hy : Inside X Y Z) (hv : Inside X V Z) : Y = V := by
  obtain ⟨r,hr,er⟩ := hy
  obtain ⟨t,ht,et⟩ := hv
  have e := er.symm.trans et
  rcases lt_trichotomy r t with h|h|h
  · exact (cy _ (shorter hr ht h e) hV).elim
  · subst t
    have hn : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    exact sub_left_inj.mp (mul_left_cancel₀ hn (add_left_cancel e))
  · exact (cv _ (shorter ht hr h e.symm) hY).elim

theorem equal_cut (u : UnitPair A k b s d T)
    (m : Minimum A k j X Y) (n : Minimum A k j U V)
    (h : Inside X Y Z) (g : Inside U V Z) : X = U ∧ Y = V := by
  have e : Y = V := by
    rcases le_total ‖Z-V‖ ‖Z-Y‖ with h₁|h₁
    · exact strict_nearest h (m.minimal _ m.left _ n.right) h₁
    · exact (strict_nearest g (n.minimal _ n.left _ m.right) h₁).symm
  subst V
  exact ⟨same_ray m.left.1.1 n.left.1.1 (fun W hW => m.clear u W (inside_swap hW))
    (fun W hW => n.clear u W (inside_swap hW)) (inside_swap h) (inside_swap g),rfl⟩

theorem disjoint_cut (u : UnitPair A k b s d T) (hjl : j < l)
    (m : Minimum A k j X Y) (n : Minimum A k l U V)
    (h : Inside X Y Z) (g : Inside U V Z) : False := by
  have h₀ : (j:ℝ)+1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt hjl
  have hy : Y ∈ lowerClass A k l := ⟨m.right.1,(m.forced u).2.1.trans_le h₀⟩
  have hu : U ∈ upperClass A k j := ⟨n.left.1,h₀.trans_eq (n.forced u).1.symm⟩
  have e : Y = U := by
    rcases le_total ‖Z-U‖ ‖Z-Y‖ with h₁|h₁
    · exact strict_nearest h (m.minimal _ m.left _ hu) h₁
    · have h₂ := n.minimal _ hy _ n.right
      rw [norm_sub_rev V U,norm_sub_rev V Y] at h₂
      exact (strict_nearest (inside_swap g) h₂ h₁).symm
  subst U
  have ex := same_ray m.left.1.1 n.right.1.1 (fun W hW => m.clear u W (inside_swap hW))
    (n.clear u) (inside_swap h) g
  subst V
  linarith only [m.left.2,n.right.2,h₀]

/-- The cut lengths can be bounded both by the radius and by
the distance between the two marks. -/
def Between (A : Reading) (k : Sectors A.γ) (j : ℤ) : Prop :=
  (A.R ∈ lowerClass A k j ∧ Complex.I ∈ upperClass A k j) ∨
  (Complex.I ∈ lowerClass A k j ∧ A.R ∈ upperClass A k j)

theorem forced (u : UnitPair A k b s d T) (h : Between A k j) :
    ∃ X Y, Minimum A k j X Y ∧ 0 < ‖Y-X‖ ∧ ‖Y-X‖ ≤ min 1 ‖A.R-Complex.I‖ ∧
      ∃ t ∈ T, Inside X Y (predPoint A t) ∧ ‖predPoint A t‖ < 1 := by
  have ne : (lowerClass A k j).Nonempty ∧ (upperClass A k j).Nonempty := by
    rcases h with h|h <;> exact ⟨⟨_,h.1⟩,_,h.2⟩
  obtain ⟨X,Y,m⟩ := exists_minimum u ne.1 ne.2
  obtain ⟨t,ht,hz⟩ := (m.forced u).2.2.2
  refine ⟨X,Y,m,m.dist_pos,le_min (m.short u) ?_,t,ht,hz,hit_norm m hz⟩
  rcases h with h|h
  · rw [norm_sub_rev A.R Complex.I]
    exact m.minimal _ h.1 _ h.2
  · exact m.minimal _ h.1 _ h.2

theorem threshold_range (u : UnitPair A k b s d T) :
    ∃ lo hi : ℤ, lo < hi ∧ (hi:ℝ) - lo = |A.φ A.r - A.φ A.c| ∧
      ∀ j ∈ Ico lo hi, Between A k j := by
  have r : A.R ∈ window A := ⟨⟨A.r,A.data.atR⟩, A.unit.le⟩
  have c : Complex.I ∈ window A := ⟨⟨A.c,A.data.atC⟩, Complex.norm_I.le⟩
  obtain ⟨m,hm⟩ := integral u r
  obtain ⟨n,hn⟩ := integral u c
  have diff : A.φ A.r - A.φ A.c = (m:ℝ)-n := by linarith only [marks u, hm, hn]
  rw [diff]
  rcases lt_trichotomy m n with h|h|h
  · refine ⟨m,n,h,by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (by exact_mod_cast h))],?_⟩
    intro j hj
    exact Or.inl ⟨⟨r,hm.trans_le (by exact_mod_cast hj.1)⟩,
      c,le_trans (by exact_mod_cast Int.add_one_le_of_lt hj.2) hn.ge⟩
  · rw [h,sub_self] at diff
    exact (A.gap (sub_eq_zero.mp diff)).elim
  · refine ⟨n,m,h,(abs_of_pos (sub_pos.mpr (by exact_mod_cast h))).symm,?_⟩
    intro j hj
    exact Or.inr ⟨⟨c,hn.trans_le (by exact_mod_cast hj.1)⟩,
      r,le_trans (by exact_mod_cast Int.add_one_le_of_lt hj.2) hm.ge⟩

/-- The absolute gap counts distinct required prediction points, one
on each of a disjoint family of open minimizing chords. -/
theorem simultaneous (u : UnitPair A k b s d T) :
    ∃ lo hi : ℤ, lo < hi ∧ (hi:ℝ) - lo = |A.φ A.r - A.φ A.c| ∧
      ∃ (X Y : Ico lo hi → ℂ) (t : Ico lo hi → Triple),
        (∀ j : Ico lo hi, Minimum A k j.val (X j) (Y j) ∧ 0 < ‖Y j-X j‖ ∧
          ‖Y j-X j‖ ≤ min 1 ‖A.R-Complex.I‖ ∧ t j ∈ T ∧
          Inside (X j) (Y j) (predPoint A (t j)) ∧ ‖predPoint A (t j)‖ < 1) ∧
        Function.Injective (fun j => predPoint A (t j)) := by
  obtain ⟨lo,hi,hlt,he,h⟩ := threshold_range u
  have allCuts (j : Ico lo hi) := forced u (h j j.2)
  choose X Y hxy using allCuts
  choose t ht using fun j => (hxy j).2.2.2
  refine ⟨lo,hi,hlt,he,X,Y,t,fun j =>
    ⟨(hxy j).1,(hxy j).2.1,(hxy j).2.2.1,ht j⟩,?_⟩
  intro i j e
  apply Subtype.ext
  change predPoint A (t i) = predPoint A (t j) at e
  have hh : Inside (X i) (Y i) (predPoint A (t j)) := e ▸ (ht i).2.1
  rcases lt_trichotomy i.val j.val with h₁|h₁|h₁
  · exact (disjoint_cut u h₁ (hxy i).1 (hxy j).1 hh (ht j).2.1).elim
  · exact h₁
  · exact (disjoint_cut u h₁ (hxy j).1 (hxy i).1 (ht j).2.1 hh).elim

end SquarePeg.CutFamily
end
