import SquarePeg.SixWalls

/-!
# Tilting the first and last squared lengths

A continuous separation of the two orders would let us choose
strictly monotone lengths whenever the three directions balance.
-/
noncomputable section
namespace SquarePeg.Six
open Set Real

variable {X : Type*} [MetricSpace X] {T : Cut X} {g : X → ℝ}

structure Signs (T : Cut X) (g : X → ℝ) : Prop where
  cont : Continuous g
  up : ∀ x ∈ T.up, g x = 1
  down : ∀ x ∈ T.down, g x = -1

def low (T : Cut X) (g : X → ℝ) (x : X) :=
  Real.exp (-g x * tilt (T.u x) (T.a x))

def high (T : Cut X) (g : X → ℝ) (x : X) :=
  Real.exp (g x * tilt (T.v x) (T.b x))

theorem tilt_cont {u : X → ℂ} {a : X → ℝ} (hu : Continuous u) (ha : Continuous a) :
    Continuous (fun x => tilt (u x) (a x)) :=
  (hu.sub continuous_const).norm.add (ha.sub continuous_const).abs

private theorem negOne {u : ℂ} (e : u = -1) (a : ℝ) : 0 < tilt u a := by
  apply tilt_pos
  intro h
  have r := congrArg Complex.re (e.symm.trans h.1)
  norm_num at r

theorem Signs.replace (s : Signs T g) : Replace T (low T g) (high T g) := by
  refine ⟨(s.cont.neg.mul (tilt_cont T.cu T.ca)).rexp,
    (s.cont.mul (tilt_cont T.cv T.cb)).rexp,fun _ => exp_pos _,fun _ => exp_pos _,?_,?_,?_,?_,?_⟩
  · intro x e f
    simp [low,tilt,e,f]
  · intro x e f
    simp [high,tilt,e,f]
  · intro x e
    have p := negOne e (T.a x)
    rcases lt_or_gt_of_ne ((T.safe x).one e) with l|l
    · refine Or.inl ⟨l,?_⟩
      unfold low
      rw [s.up x (Or.inl ⟨e,l.le⟩),Real.exp_lt_one_iff]
      linarith
    refine Or.inr ⟨l,?_⟩
    unfold low
    rw [s.down x (Or.inl ⟨e,l.le⟩),Real.one_lt_exp_iff]
    linarith
  · intro x e
    have p := negOne e (T.b x)
    rcases lt_or_gt_of_ne ((T.safe x).two e) with l|l
    · refine Or.inl ⟨l,?_⟩
      unfold high
      rw [s.down x (Or.inr (Or.inl ⟨e,l.le⟩)),Real.exp_lt_one_iff]
      linarith
    refine Or.inr ⟨l,?_⟩
    unfold high
    rw [s.up x (Or.inr (Or.inl ⟨e,l.le⟩)),Real.one_lt_exp_iff]
    linarith
  · intro x e
    have p : 0 < tilt (T.u x) (T.a x) + tilt (T.v x) (T.b x) := by
      by_cases b : T.v x = 1
      · exact add_pos_of_pos_of_nonneg (negOne (e.trans (congrArg Neg.neg b)) _)
          (tilt_nonneg _ _)
      exact add_pos_of_nonneg_of_pos (tilt_nonneg _ _) (tilt_pos fun t => b t.1)
    rcases lt_or_gt_of_ne ((T.safe x).three e) with l|l
    · refine Or.inl ⟨l,?_⟩
      unfold low high
      rw [s.up x (Or.inr (Or.inr ⟨e,l.le⟩)),Real.exp_lt_exp]
      linarith
    refine Or.inr ⟨l,?_⟩
    unfold low high
    rw [s.down x (Or.inr (Or.inr ⟨e,l.le⟩)),Real.exp_lt_exp]
    linarith

/-- The two faces record all equal squared directions with equal lengths. -/
def Cut.full (T : Cut X) : Prop :=
  ∀ x, ((T.u x = 1 ∧ T.a x = 1) ∨ (T.v x = 1 ∧ T.b x = 1)) → x ∈ T.face

variable [CompactSpace X]

theorem Signs.zero (s : Signs T g) (f : T.full) :
    ∃ x ∉ T.face, x ∈ T.region ∧ g x = 0 := by
  obtain ⟨x,hx,u,m⟩ := s.replace.hit
  have a := tilt_pos (u := T.u x) (a := T.a x) (fun e => hx (f x (Or.inl e)))
  have b := tilt_pos (u := T.v x) (a := T.b x) (fun e => hx (f x (Or.inr e)))
  refine ⟨x,hx,u,?_⟩
  unfold low high at m
  simp only [exp_lt_one_iff,one_lt_exp_iff] at m
  rcases lt_trichotomy (g x) 0 with e|e|e
  · exact (m (Or.inr ⟨mul_pos (neg_pos.mpr e) a,mul_neg_of_neg_of_pos e b⟩)).elim
  · exact e
  exact (m (Or.inl ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos e) a,mul_pos e b⟩)).elim

end SquarePeg.Six
