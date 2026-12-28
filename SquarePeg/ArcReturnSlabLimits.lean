import SquarePeg.ArcReturnSlabBand
import SquarePeg.ArcReturnReturnCollision
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {b : Bool} {m z : Circle}

theorem Reaches.choose (h : Reaches γ ρ k b m z)
    {P : Circle × Circle × Circle → Prop} (p : ∀ᶠ x in 𝓝 (m,z,z), P x) :
    ∃ (a v : Circle) (r : ℝ) (K : Set (Circle × Circle)), InsidePairs γ ρ k b K ∧
    (a,rot a (1/2)) ∈ K ∧ (v,rot v r) ∈ K ∧ P (a,v,rot v r) := by
  obtain ⟨δ,dp,w⟩ := Metric.eventually_nhds_iff.mp p
  obtain ⟨a,v,r,K,ok,i,j,d⟩ := h δ dp
  exact ⟨a,v,r,K,ok,i,j,w d⟩

theorem Reaches.closed (h : Reaches γ ρ k b m z) {S : Set (Circle × Circle × Circle)}
    (cl : IsClosed S)
    (holds : ∀ (a v : Circle) (r : ℝ) (K : Set (Circle × Circle)), InsidePairs γ ρ k b K →
      (a,rot a (1/2)) ∈ K → (v,rot v r) ∈ K → (a,v,rot v r) ∈ S) :
    (m,z,z) ∈ S := by
  by_contra bad
  obtain ⟨a,v,r,K,ok,i,j,n⟩ := h.choose (cl.isOpen_compl.eventually_mem bad)
  exact n (holds a v r K ok i j)

def toward (b : Bool) (z : Circle) := if b then px z else -px z
def across (b : Bool) (z : Circle) := if b then py z else -py z
theorem toward_c (b : Bool) : Continuous (toward b) := by
  cases b
  · exact px_c.neg
  exact px_c
theorem across_c (b : Bool) : Continuous (across b) := by
  cases b
  · exact py_c.neg
  exact py_c

theorem along_order {p : Circle × Circle} (i : Directed b p) :
    0 < across b p.1 ∧ across b p.2 < 0 := by
  cases b <;> simpa [Directed,across] using i

theorem forward_half {p : Circle × Circle} (i : Directed b p)
    (d : px p.1 * py p.2 - py p.1 * px p.2 ≤ 0) :
    0 ≤ toward b p.1 ∨ 0 ≤ toward b p.2 := by
  obtain ⟨a,v⟩ := along_order i
  have e : toward b p.1 * across b p.2 - across b p.1 * toward b p.2 ≤ 0 := by
    cases b <;> simpa [toward,across] using d
  by_contra! n
  linarith [mul_pos_of_neg_of_neg n.1 v,mul_neg_of_pos_of_neg a n.2]

theorem Reaches.end_value (h : Reaches γ ρ k b m z) : toward b z = 1 := by
  let S := {p : Circle × Circle × Circle |
    (0 ≤ across b p.2.1 ∧ across b p.2.2 ≤ 0) ∧
    (0 ≤ toward b p.2.1 ∨ 0 ≤ toward b p.2.2)}
  have l : Continuous (fun p : Circle × Circle × Circle => p.2.1) := continuous_fst.comp continuous_snd
  have r : Continuous (fun p : Circle × Circle × Circle => p.2.2) := continuous_snd.comp continuous_snd
  have cl : IsClosed S :=
    ((isClosed_le continuous_const ((across_c b).comp l)).inter
      (isClosed_le ((across_c b).comp r) continuous_const)).inter
      ((isClosed_le continuous_const ((toward_c b).comp l)).union
        (isClosed_le continuous_const ((toward_c b).comp r)))
  have ok : (m,z,z) ∈ S := by
    apply h.closed cl
    intro a v r K k _ j
    obtain ⟨d,_,e⟩ := k.2 _ j
    obtain ⟨x,y⟩ := along_order d
    exact ⟨⟨x.le,y.le⟩,forward_half d e⟩
  have az : across b z = 0 := le_antisymm ok.1.2 ok.1.1
  have tz : 0 ≤ toward b z := ok.2.elim id id
  have j : toward b z * toward b z + across b z * across b z = 1 := by
    cases b <;> simpa [toward,across] using unit_eq z
  rw [az] at j
  nlinarith

theorem Reaches.mid_off (h : Reaches γ ρ k b m z)
    (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (s : SplitSlab γ) (o : OpenSlab ρ) :
    py m ≠ 0 := by
  let F := fun a : Circle => ρ (third (γ a) (γ (rot a (1/2))))
  let G := fun a : Circle => ρ (fourth (γ a) (γ (rot a (1/2))))
  have cv := c.comp (rot_c (continuous_id (X := Circle)) (continuous_const (y := (1:ℝ)/2)))
  have base := (continuous_const (y := Complex.I)).mul (cv.sub c)
  have cF : Continuous F := cr.comp (c.add base)
  have cG : Continuous G := cr.comp (cv.add base)
  let S := {p : Circle × Circle × Circle | (0 ≤ F p.1 ∧ 0 ≤ G p.1) ∧ G p.1 = k * F p.1}
  have cl : IsClosed S := ((isClosed_le continuous_const (cF.comp continuous_fst)).inter
    (isClosed_le continuous_const (cG.comp continuous_fst))).inter
    (isClosed_eq (cG.comp continuous_fst) (continuous_const.mul (cF.comp continuous_fst)))
  have ok : (m,z,z) ∈ S := by
    apply h.closed cl
    intro a v r K u i _
    obtain ⟨f,g,e⟩ := (u.2 _ i).2.1
    exact ⟨⟨f.le,g.le⟩,e⟩
  have e : G m = k * F m := ok.2
  have fp : 0 < F m := lt_of_le_of_ne ok.1.1 (by
    intro q
    have a : G m = 0 := by rw [e,← q,mul_zero]
    exact miss (exact_corner (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne m (by constructor <;> norm_num))) ((bd _).mp q.symm) ((bd _).mp a)))
  have kp : 0 < k := by
    obtain ⟨_,_,_,_,u,i,_⟩ := h 1 one_pos
    obtain ⟨f,g,t⟩ := (u.2 _ i).2.1
    rw [t] at g
    exact pos_of_mul_pos_left g f.le
  have gp : 0 < G m := by rw [e]; exact mul_pos kp fp
  have det : px m * py (rot m (1/2)) - py m * px (rot m (1/2)) ≤ 0 := by
    rw [chord_eq]; exact sine_sign le_rfl (by norm_num)
  exact (no_axis s o (k := k) (z := m) (w := rot m (1/2)) ⟨fp,gp,e⟩ det).1
end SquarePeg.ArcReturn
