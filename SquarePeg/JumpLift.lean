import SquarePeg.SidePasting

/-!
# A localized full turn on the comparison edge

Multiply the positive-side indicator of an arbitrary real residual
by a continuous real weight. At its zeros the weight is one for the
specified sector jump, zero for other contacts. Subtracting one turn
on the positive side of the cut gives a real continuous lift.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set Filter Topology Real RelativePhase

variable {X : Type*} [MetricSpace X] {r w : X → ℝ} {a b : X → ℤ}

def takePos (r w : X → ℝ) (x : X) := if 0 < r x then w x else 0

private theorem take_cont (hr : Continuous r) (hw : Continuous w)
    (x : X) (ok : r x = 0 → w x = 0) : ContinuousAt (takePos r w) x := by
  rcases lt_trichotomy (r x) 0 with h|h|h
  · apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hr.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact (if_neg (not_lt.mpr (le_of_lt hy))).symm
  · apply Metric.continuousAt_iff.mpr
    intro ε he
    obtain ⟨δ,hd,hδ⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := x)) ε he
    refine ⟨δ,hd,fun y hy => ?_⟩
    specialize hδ hy
    rw [ok h] at hδ
    simp only [takePos,h,lt_self_iff_false,↓reduceIte]
    split
    · exact hδ
    · simpa using he
  apply hw.continuousAt.congr
  filter_upwards [hr.continuousAt.eventually (lt_mem_nhds h)] with y hy
  exact (if_pos (show 0 < r y from hy)).symm

def lift (r w : X → ℝ) (a b : X → ℤ) (x : X) :=
  takePos r w x - takePos (cut r a b) (fun _ => 1) x

theorem Data.cont_lift (d : Data r a b)
    (l : (left r a b).Nonempty) (k : (right r a b).Nonempty)
    (hw : Continuous w)
    (one : ∀ x ∈ selected r a b, w x = 1)
    (zero : ∀ x, r x = 0 → x ∉ selected r a b → w x = 0) :
    Continuous (lift r w a b) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ selected r a b
  · have t := take_cont d.cont (hw.sub (continuous_const (y := (1:ℝ)))) x
      (fun _ => sub_eq_zero.mpr (one x h))
    apply t.congr
    filter_upwards [d.open_zone.mem_nhds (selected_subset_zone h)] with y hy
    simp only [lift,takePos,Pi.sub_apply,d.local_sign l k hy]
    split <;> simp
  exact (take_cont d.cont hw x (fun e => zero x e h)).sub
    (take_cont continuous_cut continuous_const x
      (fun e => False.elim (h ((d.cut_sign l k x).2.2.mp e))))

theorem Data.essential (d : Data r a b) [PreconnectedSpace X]
    (p q : X) (lo : p ∉ right r a b) (hi : q ∉ left r a b)
    (hw : Continuous w) (wp : w p = 0) (wq : w q = 0)
    (one : ∀ x ∈ selected r a b, w x = 1)
    (zero : ∀ x, r x = 0 → x ∉ selected r a b → w x = 0) :
    Essential {p,q} (fun x => Circle.exp (2*π*takePos r w x)) := by
  have l : (left r a b).Nonempty := ⟨_,(cover _ _ _ p).resolve_right lo⟩
  have k : (right r a b).Nonempty := ⟨_,(cover _ _ _ q).resolve_left hi⟩
  have hp : lift r w a b p = 0 := by
    simp [lift,takePos,wp,not_lt.mpr ((d.cut_sign l k p).1.mpr lo).le]
  have hq : lift r w a b q = -1 := by
    simp [lift,takePos,wq,(d.cut_sign l k q).2.1.mpr hi]
  rintro ⟨m,cm,em,zm⟩
  let u := fun x => m x - 2*π*lift r w a b x
  have hu : Continuous u := cm.sub (continuous_const.mul (d.cont_lift l k hw one zero))
  obtain ⟨x,_,hx⟩ := isPreconnected_univ.intermediate_value (mem_univ p)
    (mem_univ q) hu.continuousOn (show π ∈ Icc (u p) (u q) by
      simp only [u,hp,hq,zm p (by simp),zm q (by simp)]
      constructor <;> linarith [pi_pos])
  apply Circle.exp_pi_ne_one
  rw [← hx]
  unfold u lift
  rw [Circle.exp_sub,mul_sub,Circle.exp_sub,em]
  have hh : Circle.exp (2*π*takePos (cut r a b) (fun _ => 1) x) = 1 := by
    unfold takePos
    split <;> simp [Circle.exp_two_pi]
  rw [hh, div_one, div_self']

end SquarePeg.SidePasting
