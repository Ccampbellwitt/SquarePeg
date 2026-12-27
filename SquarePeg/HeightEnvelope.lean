import SquarePeg.DropCost

/-!
# The largest height loss across a cut

Take the highest point up to a cut and the lowest point from the cut
through the chosen endpoint. The two heights are monotone functions of
the cut. Adding a global extreme to each set makes the formulas valid
even for an empty interval of abscissae. It has no effect if the set
already contains a point.
-/

noncomputable section
namespace SquarePeg.HeightEnvelope
open Set ProfileSteps

variable {B : Set Point} {x y T : ℝ} {d c : Point}

def past (B : Set Point) (x : ℝ) : Set Point := B ∩ {p | p.1 ≤ x}
def future (B : Set Point) (T x : ℝ) : Set Point := B ∩ {p | x ≤ p.1 ∧ p.1 ≤ T}

def highs (B : Set Point) (x : ℝ) : Set ℝ :=
  insert (sInf (Prod.snd '' B)) (Prod.snd '' past B x)

def lows (B : Set Point) (T x : ℝ) : Set ℝ :=
  insert (sSup (Prod.snd '' B)) (Prod.snd '' future B T x)

def high (B : Set Point) (x : ℝ) := sSup (highs B x)
def low (B : Set Point) (T x : ℝ) := sInf (lows B T x)
def loss (B : Set Point) (T x : ℝ) := high B x - min (high B x) (low B T x)

private theorem past_compact (k : IsCompact B) (x : ℝ) : IsCompact (past B x) :=
  k.inter_right (isClosed_le continuous_fst continuous_const)

private theorem future_compact (k : IsCompact B) (T x : ℝ) : IsCompact (future B T x) :=
  k.inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_const))

private theorem highs_bdd (k : IsCompact B) (x : ℝ) : BddAbove (highs B x) :=
  (((past_compact k x).image continuous_snd).insert _).bddAbove

private theorem lows_bdd (k : IsCompact B) (T x : ℝ) : BddBelow (lows B T x) :=
  (((future_compact k T x).image continuous_snd).insert _).bddBelow

theorem high_mono (k : IsCompact B) : Monotone (high B) := by
  intro x y h
  apply csSup_le_csSup (highs_bdd k y) ⟨_,mem_insert _ _⟩
  rintro _ (e|⟨p,⟨a,b⟩,rfl⟩)
  · exact Or.inl e
  · exact Or.inr ⟨p,⟨a,le_trans b h⟩,rfl⟩

theorem low_mono (k : IsCompact B) (T : ℝ) : Monotone (low B T) := by
  intro x y h
  apply csInf_le_csInf (lows_bdd k T x) ⟨_,mem_insert _ _⟩
  rintro _ (e|⟨p,⟨a,b,c⟩,rfl⟩)
  · exact Or.inl e
  · exact Or.inr ⟨p,⟨a,h.trans b,c⟩,rfl⟩

theorem past_le (k : IsCompact B) (h : d ∈ past B x) : d.2 ≤ high B x :=
  le_csSup (highs_bdd k x) (Or.inr ⟨d,h,rfl⟩)

theorem le_future (k : IsCompact B) (h : c ∈ future B T x) : low B T x ≤ c.2 :=
  csInf_le (lows_bdd k T x) (Or.inr ⟨c,h,rfl⟩)

theorem high_at (k : IsCompact B) (h : (past B x).Nonempty) :
    ∃ d ∈ past B x, high B x = d.2 := by
  obtain ⟨p,hp,top⟩ := (past_compact k x).exists_isMaxOn h continuous_snd.continuousOn
  refine ⟨p,hp,le_antisymm (csSup_le ⟨_,mem_insert _ _⟩ ?_) (past_le k hp)⟩
  rintro _ (rfl|⟨q,hq,rfl⟩)
  · exact csInf_le (k.image continuous_snd).bddBelow ⟨p,hp.1,rfl⟩
  · exact top hq

theorem low_at (k : IsCompact B) (h : (future B T x).Nonempty) :
    ∃ c ∈ future B T x, low B T x = c.2 := by
  obtain ⟨p,hp,bot⟩ := (future_compact k T x).exists_isMinOn h continuous_snd.continuousOn
  refine ⟨p,hp,le_antisymm (le_future k hp) (le_csInf ⟨_,mem_insert _ _⟩ ?_)⟩
  rintro _ (rfl|⟨q,hq,rfl⟩)
  · exact le_csSup (k.image continuous_snd).bddAbove ⟨p,hp.1,rfl⟩
  · exact bot hq

theorem loss_nonneg (B : Set Point) (T x : ℝ) : 0 ≤ loss B T x :=
  sub_nonneg.mpr (min_le_left _ _)

theorem drop_le (k : IsCompact B) (hd : d ∈ B) (hc : c ∈ B) (ht : c.1 ≤ T)
    (hx : x ∈ Icc d.1 c.1) : d.2 - c.2 ≤ loss B T x :=
  sub_le_sub (past_le k ⟨hd,hx.1⟩) ((min_le_right _ _).trans (le_future k ⟨hc,hx.2,ht⟩))

theorem loss_at (k : IsCompact B) (h : 0 < loss B T x) :
    ∃ d ∈ past B x, ∃ c ∈ future B T x, loss B T x = d.2 - c.2 := by
  have lt : low B T x < high B x := by
    by_contra! bad
    simp [loss,min_eq_left bad] at h
  have b : B.Nonempty := by
    apply Classical.byContradiction
    intro e
    rw [not_nonempty_iff_eq_empty.mp e] at lt
    simp [low,lows,future,high,highs,past] at lt
  have ne : (past B x).Nonempty := by
    apply Classical.byContradiction
    intro e
    have hx : high B x = sInf (Prod.snd '' B) := by
      simp [high,highs,not_nonempty_iff_eq_empty.mp e]
    rw [hx] at lt
    apply lt.not_le
    refine le_csInf (s := lows B T x) ⟨_,mem_insert _ _⟩ ?_
    rintro _ (rfl|⟨p,hp,rfl⟩)
    · obtain ⟨p,hp⟩ := b
      exact (csInf_le (k.image continuous_snd).bddBelow ⟨p,hp,rfl⟩).trans
        (le_csSup (k.image continuous_snd).bddAbove ⟨p,hp,rfl⟩)
    · exact csInf_le (k.image continuous_snd).bddBelow ⟨p,hp.1,rfl⟩
  obtain ⟨d,hd,eh⟩ := high_at k ne
  have ne' : (future B T x).Nonempty := by
    apply Classical.byContradiction
    intro e
    have hl : low B T x = sSup (Prod.snd '' B) := by
      simp [low,lows,not_nonempty_iff_eq_empty.mp e]
    rw [hl,eh] at lt
    exact lt.not_le (le_csSup (k.image continuous_snd).bddAbove ⟨d,hd.1,rfl⟩)
  obtain ⟨c,hc,el⟩ := low_at k ne'
  exact ⟨d,hd,c,hc,by rw [loss,min_eq_right lt.le,eh,el]⟩

end SquarePeg.HeightEnvelope
end
