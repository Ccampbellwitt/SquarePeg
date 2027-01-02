import SquarePeg.SixPhase

/-!
# Opposite length orders on a single family of centered pairs

The six marked vertices give three possible ordered pairs of
chords. At a merger two selections coincide and the third has
trivial phase. The relative square-root obstruction is an input
from the parity calculation on paper.
-/
noncomputable section
namespace SquarePeg.Six
open Set AlignedIncidence RelativePhase

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- All three maps remember the same marked configuration.
A point of Y may retain additional data alongside its selected pair. -/
structure Triple (X Y : Type*) [MetricSpace X] [MetricSpace Y] where
  p : X → Y
  q : X → Y
  r : X → Y
  cp : Continuous p
  cq : Continuous q
  cr : Continuous r
  face : Set X

def Triple.phase (T : Triple X Y) (z : Y → ℂ) (x : X) : Circle :=
  bearing (z (T.p x)) * bearing (z (T.q x)) / bearing (z (T.r x))

def Triple.Merges (T : Triple X Y) (z : Y → ℂ) : Prop :=
  ∀ x ∈ T.face, (z (T.p x) = 1 ∧ T.q x = T.r x) ∨
    (z (T.q x) = 1 ∧ T.p x = T.r x)

def NoRoot (F : X → Circle) (E : Set X) : Prop :=
  ¬ ∃ u : X → Circle, Continuous u ∧ (∀ x, u x ^ 2 = F x) ∧ ∀ x ∈ E, u x = 1

theorem NoRoot.block {F : X → Circle} {E : Set X} (h : NoRoot F E) :
    Essential E F := by
  rintro ⟨l,cl,ex,zero⟩
  refine h ⟨fun x => Circle.exp (l x / 2),Circle.exp.continuous.comp (cl.div_const _),?_,?_⟩
  · intro x
    rw [pow_two,← Circle.exp_add,add_halves,ex]
  · intro x hx
    simp [zero x hx]

theorem Triple.blocked {z : Y → ℂ} (T : Triple X Y) (m : T.Merges z)
    (h : NoRoot (T.phase z) T.face) : Blocked z := by
  rintro ⟨l,cl,ex,zero⟩
  refine h.block ⟨fun x => l (T.p x) + l (T.q x) - l (T.r x),
    ((cl.comp T.cp).add (cl.comp T.cq)).sub (cl.comp T.cr),?_,?_⟩
  · intro x
    rw [Circle.exp_sub,Circle.exp_add,ex,ex,ex]
    rfl
  · intro x hx
    dsimp only
    rcases m x hx with ⟨u,e⟩ | ⟨u,e⟩
    · rw [zero _ u,zero_add,e,sub_self]
    rw [zero _ u,add_zero,e,sub_self]

def pairTest (angle a b : Y → ℝ) (y : Y) : ℂ :=
  ⟨1-angle y,b y-a y⟩

/-- Angles are in quarter turns. -/
structure Passage (angle a b : Y → ℝ) (S : Set Y) : Prop where
  compact : IsCompact S
  connected : IsConnected S
  side : ∀ y ∈ S, 1 ≤ angle y
  long : ∃ y ∈ S, angle y = 1 ∧ a y < b y
  short : ∃ y ∈ S, angle y = 1 ∧ b y < a y
  equal : ∃ y ∈ S, 1 < angle y ∧ a y = b y

variable [CompactSpace Y]

theorem Triple.passage (T : Triple X Y) {angle a b : Y → ℝ}
    (ca : Continuous angle) (ha : Continuous a) (hb : Continuous b)
    (no : ∀ y, angle y = 1 → a y ≠ b y)
    (m : T.Merges (pairTest angle a b))
    (h : NoRoot (T.phase (pairTest angle a b)) T.face) :
    ∃ S : Set Y, Passage angle a b S := by
  let z := pairTest angle a b
  have c : Continuous z := by
    have c₁ : Continuous (fun y => ((1 - angle y : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_const.sub ca)
    have c₂ : Continuous (fun y => ((b y - a y : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (hb.sub ha)).mul continuous_const
    apply (c₁.add c₂).congr
    intro y
    apply Complex.ext <;> simp [z,pairTest]
  have n (y : Y) : z y ≠ 0 := by
    intro e
    have e₁ : 1 - angle y = 0 := congrArg Complex.re e
    have e₂ : b y - a y = 0 := congrArg Complex.im e
    exact no y (sub_eq_zero.mp e₁).symm (sub_eq_zero.mp e₂).symm
  obtain ⟨S,k,d,l,⟨x,hx,rx,ix⟩,⟨y,hy,ry,iy⟩⟩ := Six.passage c n (T.blocked m h)
  have side (u : Y) (hu : u ∈ S) : 1 ≤ angle u := sub_nonpos.mp (l hu)
  have lx : a x < b x := sub_pos.mp ix
  have ly : b y < a y := sub_neg.mp iy
  refine ⟨S,k,d,side,⟨x,hx,(sub_eq_zero.mp rx).symm,lx⟩,
    ⟨y,hy,(sub_eq_zero.mp ry).symm,ly⟩,?_⟩
  obtain ⟨t,ht,zero⟩ := d.isPreconnected.intermediate_value hx hy
    (ha.sub hb).continuousOn (show (0 : ℝ) ∈ Icc (a x-b x) (a y-b y) from
      ⟨(sub_neg.mpr lx).le,(sub_pos.mpr ly).le⟩)
  have e : a t = b t := sub_eq_zero.mp zero
  exact ⟨t,ht,lt_of_le_of_ne (side t ht) (fun r => no t r.symm e),e⟩

end SquarePeg.Six
