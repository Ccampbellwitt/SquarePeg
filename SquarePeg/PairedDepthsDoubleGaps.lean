import SquarePeg.PairedDepthsTwoLevels

/-!
# The three record obstructions exclude a continuum of double hits

Work at one positive upper mark on the second arm. At the lower
scale all marks may be taken small. We never need to extend a
root past the boundary of a positive-depth chart.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

structure SouthNorth (f g : ℝ → ℝ) (s u t : ℝ) : Prop where
  pos : 0 < t
  ordered : s < u
  a : leftChange f s t (f s+g t) = 0
  b : rightChange g s t (f s+g t) < 0
  c : leftChange f u t (f u+g t) = 0
  d : 0 < rightChange g u t (f u+g t)

def firstInner (f g : ℝ → ℝ) (s t : ℝ) := s-(f s+g t)
def secondInner (f g : ℝ → ℝ) (s t : ℝ) := t-(f s+g t)

variable {f g : ℝ → ℝ} {s u t L m : ℝ}

theorem SouthNorth.obstructions (h : SouthNorth f g s u t) (hf : InCone f) (hg : InCone g) :
    let e := secondInner f g s t - secondInner f g u t
    (e < 0 ∧ ¬ RecordAt g (secondInner f g u t)) ∨
    (0 < e ∧ e < u-s ∧ ¬ RecordAt (complementHeight g) (secondInner f g s t)) ∨
    (u-s < e ∧ ¬ RecordAt f (firstInner f g s t)) := by
  have dep := lt_min_iff.mp (genuine_negative hf hg
    (add_pos_of_nonneg_of_pos (nonnegative_height hf _) (hg.2 _ h.pos).1) h.a.le h.b.le)
  obtain ⟨_,ord,a,b,c,d⟩ := h
  unfold leftChange at a c
  unfold rightChange at b d
  have cases := three_record_obstructions hf hg (sub_pos.mpr ord)
    (sub_pos.mpr dep.2) (sub_pos.mpr dep.1) (x₂ := secondInner f g u t) (r₂ := firstInner f g u t)
    (by unfold firstInner secondInner; ring)
    (by unfold firstInner secondInner; linarith only [a,c])
    (by unfold secondInner; linarith only [b,d])
  dsimp only
  rcases cases with ⟨p,_,q⟩|⟨p,r,_,q⟩|⟨p,_,q⟩
  · exact Or.inl ⟨p,q⟩
  · exact Or.inr (Or.inl ⟨p,r,q⟩)
  exact Or.inr (Or.inr ⟨p,q⟩)

/-- The upper mark T only needs to occur once on the connected set. -/
theorem south_north_gap (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) {T : ℝ} (tp : 0 < T) (L : ℝ) :
    ∃ δ > (0:ℝ), ∀ {X : Type} [MetricSpace X] [ConnectedSpace X] (s u t : X → ℝ),
      Continuous s → Continuous u → Continuous t → (∀ i, SouthNorth f g (s i) (u i) (t i)) →
      ∀ i j, s i ≤ δ → t i ≤ δ → s j ∈ Icc 0 L → t j = T → False := by
  obtain ⟨m,mp,hi⟩ := negative_floor hf hg cf cg tp L
  obtain ⟨a,ha,ra⟩ := cone_record hf cf mp
  obtain ⟨b,hb,rb⟩ := cone_record hg cg mp
  obtain ⟨c,hc,rc⟩ := complement_record g hg cg mp
  refine ⟨min a (min b c),lt_min ha.1 (lt_min hb.1 hc.1),?_⟩
  intro X _ _ s u t cs cu ct all i j ls lt js jt
  let R := fun k => firstInner f g (s k) (t k)
  let V := fun k => secondInner f g (s k) (t k)
  let Y := fun k => secondInner f g (u k) (t k)
  let E := fun k => V k - Y k
  let D := fun k => u k - s k
  have cr : Continuous R := by unfold R firstInner; fun_prop
  have cv : Continuous V := by unfold V secondInner; fun_prop
  have cy : Continuous Y := by unfold Y secondInner; fun_prop
  have ce : Continuous E := cv.sub cy
  have cd : Continuous D := cu.sub cs
  have dp (k) : 0 < D k := sub_pos.mpr (all k).ordered
  have high : m ≤ R j ∧ m ≤ V j := by
    have high := hi
    rw [← jt] at high
    exact high _ js (all j).a.le (all j).b.le
  have lower : R i ≤ a ∧ V i ≤ c ∧ Y i ≤ b := by
    have dl := le_min_iff.mp (le_min_iff.mp lt).2
    unfold R V Y firstInner secondInner
    exact ⟨(sub_le_self _ (add_nonneg (nonnegative_height hf _) (nonnegative_height hg _))).trans
      (le_min_iff.mp ls).1,
      (sub_le_self _ (add_nonneg (nonnegative_height hf _) (nonnegative_height hg _))).trans dl.2,
      (sub_le_self _ (add_nonneg (nonnegative_height hf _) (nonnegative_height hg _))).trans dl.1⟩
  have cases (k) :
      (E k < 0 ∧ ¬ RecordAt g (Y k)) ∨
      (0 < E k ∧ E k < D k ∧ ¬ RecordAt (complementHeight g) (V k)) ∨
      (D k < E k ∧ ¬ RecordAt f (R k)) := (all k).obstructions hf hg
  have nz (k) (_ : k ∈ univ) : E k ≠ 0 := by
    rcases cases k with p|p|p
    · exact p.1.ne
    · exact p.1.ne'
    exact ((dp k).trans p.1).ne'
  rcases uniform_order isPreconnected_univ ce (continuous_const (y := (0:ℝ))) nz with neg|pos
  · have no : Avoids g Y := by
      intro k
      have l : E k < 0 := neg k (mem_univ _)
      rcases cases k with p|p|p
      · exact p.2
      · exact (l.not_le p.1.le).elim
      exact (l.not_le ((dp k).trans p.1).le).elim
    have h : V j - Y j < 0 := neg j (mem_univ _)
    exact no.no_crossing cy rb (i := i) (j := j) lower.2.2 (by linarith only [h,high.2,hb.2])
  have ne (k) (_ : k ∈ univ) : E k ≠ D k := by
    rcases cases k with p|p|p
    · exact (p.1.trans (dp k)).ne
    · exact p.2.1.ne
    exact p.1.ne'
  rcases uniform_order isPreconnected_univ ce cd ne with small|big
  · have no : Avoids (complementHeight g) V := by
      intro k
      rcases cases k with p|p|p
      · exact (p.1.not_le (pos k (mem_univ _)).le).elim
      · exact p.2.2
      exact (p.1.not_le (small k (mem_univ _)).le).elim
    exact no.no_crossing cv rc (i := i) (j := j) lower.2.1 (hc.2.trans high.2)
  have no : Avoids f R := by
    intro k
    rcases cases k with p|p|p
    · exact (p.1.not_le (pos k (mem_univ _)).le).elim
    · exact (p.2.1.not_le (big k (mem_univ _)).le).elim
    exact p.2
  exact no.no_crossing cr ra (i := i) (j := j) lower.1 (ha.2.trans high.1)

end SquarePeg.ArcReturn.PairedDepths
end
