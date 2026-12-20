import SquarePeg.MirrorInverse

/-!
# Unit encounters give the required periodic readings

Everything used to build both arcs, including the nonzero integral
turn, follows from a single equal-scale member in the selected band.
-/
noncomputable section
namespace SquarePeg.Mirror
open Real Set Encounter
open scoped ComplexConjugate unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)} (d : F.Calibrated H) (x : d.readings.band)

theorem turn_ne :
    d.angle x.val (F.middleR x.val) ≠ d.angle x.val (F.lastC x.val) := by
  intro h
  have e := d.difference x.val
  rw [h,sub_self] at e
  have p := d.readings.sign x
  rw [show d.readings.b x = -d.readings.c x by linarith] at p
  nlinarith [sq_nonneg (d.readings.c x)]

def reading (u : F.relative x.val.val = 1) : Reading where
  γ := F.shape x.val
  r := F.middleR x.val
  c := F.lastC x.val
  R := F.R x.val
  φ := d.angle x.val
  data := d.traversal x
  cg := F.cshape.comp (continuous_const (y := x.val) |>.prodMk continuous_id)
  wrap := by rw [Frame.shape,Frame.shape,F.period]
  inj a b m k e := F.distinct m k (sub_left_inj.mp
    ((div_left_inj' (F.nonzero x.val.val.1.property)).mp e))
  unit := (F.leg_eq _).trans u
  ne := (F.shape_distinct (d.readings.proper x).1 (d.readings.proper x).2).1
  gap := turn_ne d x

def count (l : ℤ × ℤ) : ℤ := l.1 + l.2 + 1

variable {d}

theorem fixed_count {l : ℤ × ℤ} (y : d.readings.fiber l)
    (u : F.relative y.val.val.val = 1) :
    count l ≠ 0 ∧ (reading d y.val u).φ (F.middleR y.val.val) -
      (reading d y.val u).φ (F.lastC y.val.val) = count l := by
  obtain ⟨n,p,k⟩ := (reading d y.val u).turn
  have e : d.readings.b y.val.val + d.readings.c y.val.val = n :=
    (d.difference y.val.val).symm.trans k
  have i : ⌊d.readings.b y.val.val⌋ = l.1 := congrArg Prod.fst y.property
  have j : ⌊d.readings.c y.val.val⌋ = l.2 := congrArg Prod.snd y.property
  have b := Int.floor_eq_iff.mp i
  have c := Int.floor_eq_iff.mp j
  have h := b.1.lt_of_ne (d.readings.off y.val l.1).1.symm
  have f : (l.1:ℝ) + l.2 < n := by linarith [c.1]
  have g : (n:ℝ) < (l.1:ℝ) + l.2 + 2 := by linarith [b.2,c.2]
  have a : l.1 + l.2 < n := by exact_mod_cast f
  have z : n < l.1 + l.2 + 2 := by exact_mod_cast g
  rw [show count l = n from by unfold count; omega]
  exact ⟨p,k⟩

end SquarePeg.Mirror
