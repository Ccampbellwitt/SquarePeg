import SquarePeg.PairedDepthsLevels
import SquarePeg.PairedDepthsForcedCuts

/-! # Projecting positive tangencies onto the original depth variables -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Lattice Set

def depthAction (F G : ℝ → ℝ) (p : DepthTriple) :=
  jointMass F G p.1 p.2.1 p.2.2 + ((p.2.1-p.1)^2-p.2.2^2)/2

/-- Closed error bounds. At zero error they recover the switch rule
and keep the entire family at or below the requested cutoff. -/
def actionBand (f g F G : ℝ → ℝ) (T : ℝ) (R : DepthTriple → ℝ) (ε : ℝ) :=
  {p : DepthTriple | cutoff p ≤ T + ε ∧ R p ≤ depthAction F G p ∧
    (p.2.1-p.1) * leftChange f p.1 p.2.1 p.2.2 ≤ ε * outerGap f g p ∧
    (p.1-p.2.1) * rightChange g p.1 p.2.1 p.2.2 ≤ ε * outerGap f g p}

variable {f g F G : ℝ → ℝ} {R : DepthTriple → ℝ} {s t h ε a T L : ℝ}

theorem depthAction_cont (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z) :
    Continuous (depthAction F G) := by
  have cF : Continuous F := continuous_iff_continuousAt.mpr fun z => (e z).continuousAt
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun z => (j z).continuousAt
  unfold depthAction jointMass
  fun_prop

theorem actionBand_closed (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (cr : Continuous R) (T : ℝ) :
    IsClosed {p : ℝ × DepthTriple | p.2 ∈ actionBand f g F G T R p.1} := by
  simp only [actionBand,mem_setOf_eq,setOf_and]
  unfold outerGap leftChange rightChange
  exact (isClosed_le (cutoff_cont.comp continuous_snd) (by fun_prop)).inter
    ((isClosed_le (cr.comp continuous_snd) ((depthAction_cont e j).comp continuous_snd)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))))

theorem depthAction_terrain (F G : ℝ → ℝ) (T ε : ℝ) (x : Vec) :
    depthAction F G (terrainPoint T ε x) = terrainU F G T ε x := by
  simp only [depthAction,terrainPoint,terrain_diff,terrainU]

theorem NonnegativeInner.strict_gap {p : DepthTriple} (d : NonnegativeInner f g p)
    (w : CornerLift (outerVector f g) L) (small : cutoff p ≤ L) : 0 < outerGap f g p := by
  obtain ⟨s,t,h⟩ := p
  have a := d.left
  have b := d.right
  have c := d.inner
  have hp := d.pos
  have gen := lt_min_iff.mp d.depth
  simp only [outerGap] at *
  have eq : leftChange f s t h + rightChange g s t h = f s + g t - h := by
    unfold leftChange rightChange
    linarith only [c]
  rw [← eq]
  refine (add_nonneg a b).lt_of_ne ?_
  intro z
  have h' : f s + g t = h := by linarith only [eq,z]
  have bounds := max_le_iff.mp small
  have sm : (s,t) ∈ chart L :=
    ⟨⟨(hp.trans gen.1).le,bounds.1⟩,⟨(hp.trans gen.2).le,bounds.2⟩,
      add_pos (hp.trans gen.1) (hp.trans gen.2)⟩
  apply outer_no_zero w sm <;> rw [h'] <;> linarith only [z,a,b]


theorem actionBand_zero {p : DepthTriple} (hp : NonnegativeInner f g p)
    (z : p ∈ actionBand f g F G T R 0) :
    cutoff p ≤ T ∧ CommonLevel f g (cutoff p) p ∧ R p ≤ depthAction F G p := by
  obtain ⟨h,r,a,b⟩ := z
  rw [zero_mul] at a b
  rw [add_zero] at h
  refine ⟨h,⟨rfl,hp.pos,hp.depth,hp.inner,⟨?_,?_⟩,fun _ => mul_nonneg hp.left hp.right⟩,r⟩
  · intro l
    exact le_antisymm (le_of_not_gt fun gt => (mul_pos l gt).not_le a) hp.left
  intro l
  have lt : 0 < p.1 - p.2.1 := sub_pos.mpr (sub_neg.mp l)
  exact le_antisymm (le_of_not_gt fun gt => (mul_pos lt gt).not_le b) hp.right


theorem terrain_in_band (ep : 0 < ε) (et : ε < T) {x : Vec} (hx : x ∈ domain)
    (tz : Tangent (terrainD f g T ε) x) (pos : 0 < terrainD f g T ε x 0)
    (low : R (terrainPoint T ε x) ≤ terrainU F G T ε x) :
    terrainPoint T ε x ∈ actionBand f g F G T R ε := by
  have tp := ep.trans et
  obtain ⟨i,tg⟩ := terrain_inner tp tz
  have o := sub_nonneg.mpr (terrain_outer tp tz pos).le
  obtain ⟨a,b⟩ := normal_split i tg
  obtain ⟨_,l,r⟩ := weight_control (terrainShift T x) ep
  have h := (terrain_bounds ep et hx).1
  refine ⟨h.trans (by linarith only [ep]),by rwa [depthAction_terrain],?_,?_⟩
  · simp only [terrainPoint,outerGap,terrain_diff,a,← mul_assoc]
    exact mul_le_mul_of_nonneg_right l o
  rw [show (terrainPoint T ε x).1 - (terrainPoint T ε x).2.1 =
    -(terrainShift T x) by simp only [terrainPoint,← terrain_diff T ε x]; ring]
  simp only [terrainPoint,outerGap,b,← mul_assoc]
  exact mul_le_mul_of_nonneg_right r o

end SquarePeg.ArcReturn.PairedDepths
end
