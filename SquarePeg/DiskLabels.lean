import SquarePeg.PredictionCrossing
import SquarePeg.CutLens
import SquarePeg.RhoAlphaConstruction
import SquarePeg.PinchLoopLinking

/-!
# Short chords forced by the gap

Compare the corrected phase at two boundary points with a continuous disk
branch. Minimizing at a separating threshold gives an empty lens and a
genuine parent whose prediction lies on that open chord.
-/

noncomputable section
namespace SquarePeg.DiskLabels
open Set Real Encounter SidePasting Mirror Transport AlignedIncidence
  PredictionCrossing SheetSeparation CutLens

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}

def diskArg (p X : ℂ) : ℝ := Complex.arg ((p - X) / p) / (2 * π)

private theorem disk_re {p X : ℂ} (hx : ‖X‖ < ‖p‖) :
    0 < ((p - X) / p).re := by
  have hp := lt_of_le_of_lt (norm_nonneg X) hx
  have h : (X / p).re < 1 := by
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_div]
    exact (div_lt_one hp).mpr hx
  rw [sub_div, div_self (norm_pos_iff.mp hp), Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr h

theorem diskArg_small {p X : ℂ} (hx : ‖X‖ < ‖p‖) :
    |diskArg p X| < 1/4 := by
  have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (disk_re hx))
  rw [diskArg, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem continuousAt_diskArg {p X : ℂ} (hx : ‖X‖ < ‖p‖) :
    ContinuousAt (diskArg p) X := by
  have h : (p - X) / p ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (disk_re hx))
  have cf : Continuous (fun Y : ℂ => (p - Y) / p) :=
    (continuous_const.sub continuous_id).div_const p
  have ca : ContinuousAt (fun Y : ℂ => Complex.arg ((p - Y) / p)) X :=
    (Complex.continuousAt_arg h).comp (f := fun Y : ℂ => (p - Y) / p) (x := X)
      cf.continuousAt
  exact ca.div_const (2 * π)

theorem exp_diskArg {p X : ℂ} (hx : ‖X‖ < ‖p‖) :
    Circle.exp (2 * π * diskArg p X) = bearing (p - X) / bearing p := by
  have hn : p ≠ X := fun e => hx.ne (congrArg norm e.symm)
  rw [diskArg, mul_div_cancel₀ _ (by positivity : (2:ℝ) * π ≠ 0)]
  exact PinchLoopLinking.bearing_div' (sub_ne_zero.mpr hn)
    (norm_pos_iff.mp ((norm_nonneg _).trans_lt hx))

theorem branch_eq (cal : SidePasting.Calibrated k) {x y : ℝ} {p : ℂ} (hp : 0 < k.ρ p)
    (hx : ‖A.γ x‖ < ‖p‖) (hy : ‖A.γ y‖ < ‖p‖) :
    (branch k x y p : ℝ) = chordPhase k x y p - (diskArg p (A.γ x) - diskArg p (A.γ y)) := by
  have eq : Circle.exp (2 * π * chordPhase k x y p) =
      Circle.exp (2 * π * (diskArg p (A.γ x) - diskArg p (A.γ y))) := by
    rw [exp_chordPhase cal x y hp, mul_sub, Circle.exp_sub, exp_diskArg hx,
      exp_diskArg hy, div_div_div_cancel_right]
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp eq
  have e : chordPhase k x y p - (diskArg p (A.γ x) - diskArg p (A.γ y)) = n := by
    apply mul_left_cancel₀ (by positivity : (2:ℝ) * π ≠ 0)
    linarith
  rw [e]
  have h1 := abs_lt.mp (diskArg_small hx)
  have h2 := abs_lt.mp (diskArg_small hy)
  have hb : branch k x y p = n := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  rw [hb]

def label (A : Reading) (k : Sectors A.γ) (X : ℂ) : ℝ :=
  (k.ψ X P - k.ψ X (P * A.R)) - (diskArg P X - diskArg (P * A.R) X)

def window (A : Reading) := {X ∈ range A.γ | ‖X‖ ≤ 1}

theorem target_norm (A : Reading) : ‖P * A.R‖ = √2 := by
  rw [norm_mul, P_norm, A.unit, mul_one]

theorem label_sub (u : UnitPair A k b s d T) {x y : ℝ}
    (hx : ‖A.γ x‖ < √2) (hy : ‖A.γ y‖ < √2) :
    label A k (A.γ x) - label A k (A.γ y) =
      ((branch k x y P - branch k x y (P * A.R) : ℤ) : ℝ) := by
  obtain ⟨hp,hq⟩ := u.interior
  rw [Int.cast_sub, branch_eq u.calibrated hp (x := x) (y := y) (by rwa [P_norm]) (by rwa [P_norm]),
    branch_eq u.calibrated hq (x := x) (y := y) (by rwa [target_norm]) (by rwa [target_norm])]
  unfold label chordPhase
  ring

theorem one_lt_root : (1:ℝ) < √2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]

theorem compact_window (u : UnitPair A k b s d T) :
    IsCompact (window A) :=
  (RhoAlphaConstruction.isCompact_range A.cg u.calibrated.periodic A.inj).inter_right
    (isClosed_le continuous_norm continuous_const)

theorem continuous_label (u : UnitPair A k b s d T) :
    ContinuousOn (label A k) (window A) := by
  have c {p : ℂ} (hp : 0 < k.ρ p) :
      ContinuousOn (fun X => k.ψ X p) (window A) := by
    apply k.cont.comp (continuous_id.prodMk continuous_const).continuousOn
    intro X hX
    refine ⟨hX.1,hp.le,?_⟩
    change X ≠ p
    rintro rfl
    exact hp.ne' ((k.boundary X).mpr hX.1)
  have ca {p : ℂ} (hp : ‖p‖ = √2) : ContinuousOn (diskArg p) (window A) := by
    intro X hX
    have h : ‖X‖ < ‖p‖ := by rw [hp]; exact hX.2.trans_lt one_lt_root
    exact (continuousAt_diskArg h).continuousWithinAt
  exact ((c u.interior.1).sub (c u.interior.2)).sub ((ca P_norm).sub (ca (target_norm A)))

theorem marks (u : UnitPair A k b s d T) :
    label A k A.R - label A k Complex.I = A.φ A.r - A.φ A.c := by
  have a : ‖A.γ A.r‖ < √2 := by rw [A.data.atR, A.unit]; exact one_lt_root
  have c : ‖A.γ A.c‖ < √2 := by rw [A.data.atC, Complex.norm_I]; exact one_lt_root
  obtain ⟨n, -, hn, hn'⟩ := marks_turn u
  rw [← A.data.atR, ← A.data.atC, label_sub u a c, hn', ← hn, chordPhase_sub u]

theorem origin_mem (u : UnitPair A k b s d T) : 0 ∈ window A :=
  ⟨⟨d,u.origin⟩, by simp⟩

theorem integral (u : UnitPair A k b s d T) {X : ℂ} (hx : X ∈ window A) :
    ∃ n : ℤ, label A k X - label A k 0 = n := by
  obtain ⟨x,rfl⟩ := hx.1
  rw [← u.origin]
  exact ⟨_, label_sub u (hx.2.trans_lt one_lt_root) (y := d) (by rw [u.origin,norm_zero]; positivity)⟩

def lowerClass (A : Reading) (k : Sectors A.γ) (j : ℤ) :=
  {X ∈ window A | label A k X - label A k 0 ≤ j}

def upperClass (A : Reading) (k : Sectors A.γ) (j : ℤ) :=
  {X ∈ window A | (j : ℝ) + 1 ≤ label A k X - label A k 0}

theorem alternatives (u : UnitPair A k b s d T) (j : ℤ) {W : ℂ} (hw : W ∈ window A) :
    W ∈ lowerClass A k j ∨ W ∈ upperClass A k j := by
  obtain ⟨n,hn⟩ := integral u hw
  rcases le_or_gt n j with h|h
  · left; exact ⟨hw,hn.trans_le (by exact_mod_cast h)⟩
  · right
    exact ⟨hw,le_trans (by exact_mod_cast (Int.add_one_le_of_lt h)) hn.ge⟩

theorem exists_threshold (u : UnitPair A k b s d T) :
    ∃ j : ℤ, (lowerClass A k j).Nonempty ∧ (upperClass A k j).Nonempty := by
  have r : A.R ∈ window A := ⟨⟨A.r,A.data.atR⟩, A.unit.le⟩
  have c : Complex.I ∈ window A := ⟨⟨A.c,A.data.atC⟩, Complex.norm_I.le⟩
  have ne : label A k A.R ≠ label A k Complex.I := by
    intro h
    exact A.gap (sub_eq_zero.mp ((marks u).symm.trans (sub_eq_zero.mpr h)))
  have aux {X Y : ℂ} (hx : X ∈ window A) (hy : Y ∈ window A)
      (hxy : label A k X < label A k Y) :
      ∃ j : ℤ, (lowerClass A k j).Nonempty ∧ (upperClass A k j).Nonempty := by
    obtain ⟨n,hn⟩ := integral u hx
    refine ⟨n,⟨X,hx,hn.le⟩,Y,?_⟩
    exact (alternatives u n hy).resolve_left (fun h => by linarith [h.2])
  rcases lt_or_gt_of_ne ne with h|h
  · exact aux r c h
  · exact aux c r h

/-- Nearest pair across a threshold, directed from lower to upper. -/
structure Minimum (A : Reading) (k : Sectors A.γ) (j : ℤ) (X Y : ℂ) : Prop where
  left : X ∈ lowerClass A k j
  right : Y ∈ upperClass A k j
  minimal : ∀ V ∈ lowerClass A k j, ∀ W ∈ upperClass A k j, ‖Y-X‖ ≤ ‖W-V‖

variable {j : ℤ} {X Y Z : ℂ}

private theorem min_pair_aux {E : Type*} [TopologicalSpace E] {L R : Set E}
    (l : IsCompact L) (r : IsCompact R) (hl : L.Nonempty) (hr : R.Nonempty)
    (f : E × E → ℝ) (hf : Continuous f) :
    ∃ X ∈ L, ∃ Y ∈ R, ∀ V ∈ L, ∀ W ∈ R, f (X,Y) ≤ f (V,W) := by
  obtain ⟨p,hp,hmin⟩ := (l.prod r).exists_isMinOn (hl.prod hr) hf.continuousOn
  exact ⟨p.1,hp.1,p.2,hp.2,fun v hv w hw => isMinOn_iff.mp hmin (v,w) ⟨hv,hw⟩⟩

theorem min_pair {L R : Set ℂ} (l : IsCompact L) (r : IsCompact R)
    (hl : L.Nonempty) (hr : R.Nonempty) :
    ∃ X ∈ L, ∃ Y ∈ R, ∀ V ∈ L, ∀ W ∈ R, ‖Y-X‖ ≤ ‖W-V‖ := by
  exact min_pair_aux l r hl hr (fun z => ‖z.2 - z.1‖) (by fun_prop)

theorem exists_minimum (u : UnitPair A k b s d T)
    (hl : (lowerClass A k j).Nonempty) (hr : (upperClass A k j).Nonempty) :
    ∃ X Y, Minimum A k j X Y := by
  have hw := compact_window u
  have cf : ContinuousOn (fun W => label A k W - label A k 0) (window A) :=
    (continuous_label u).sub continuousOn_const
  have l : IsCompact (lowerClass A k j) :=
    hw.of_isClosed_subset (hw.isClosed.isClosed_le cf (continuousOn_const (c := (j : ℝ))))
      (fun _ h => h.1)
  have r : IsCompact (upperClass A k j) :=
    hw.of_isClosed_subset (hw.isClosed.isClosed_le (continuousOn_const (c := (j : ℝ) + 1)) cf)
      (fun _ h => h.1)
  obtain ⟨V,hV,W,hW,hmin⟩ := min_pair l r hl hr
  exact ⟨V,W,hV,hW,hmin⟩

theorem Minimum.dist_pos (m : Minimum A k j X Y) : 0 < ‖Y-X‖ := by
  apply norm_pos_iff.mpr
  intro he
  have h := sub_eq_zero.mp he
  subst Y
  linarith [m.left.2,m.right.2]

theorem Minimum.short (m : Minimum A k j X Y) (u : UnitPair A k b s d T) :
    ‖Y-X‖ ≤ 1 := by
  rcases alternatives u j (origin_mem u) with h|h
  · exact (m.minimal _ h _ m.right).trans (by simpa using m.right.1.2 : ‖Y-0‖ ≤ 1)
  · exact (m.minimal _ m.left _ h).trans (by simpa using m.left.1.2 : ‖0-X‖ ≤ 1)

theorem Minimum.lens (m : Minimum A k j X Y) (u : UnitPair A k b s d T) :
    EmptyLens (range A.γ) X Y := by
  intro W hw hn ha hb
  rcases alternatives u j (show W ∈ window A from ⟨hw,hn⟩) with h|h
  · rw [norm_sub_rev] at hb
    exact (not_le.mpr hb) (m.minimal _ h _ m.right)
  · exact (not_le.mpr ha) (m.minimal _ m.left _ h)

theorem inside_segment (h : Inside X Y Z) : Z ∈ segment ℝ X Y := by
  obtain ⟨t,ht,rfl⟩ := h
  rw [segment_eq_image']
  exact ⟨t,⟨ht.1.le,ht.2.le⟩,by simp only [Complex.real_smul]⟩

theorem Minimum.clear (m : Minimum A k j X Y) (u : UnitPair A k b s d T) :
    ∀ Z, Inside X Y Z → Z ∉ range A.γ := by
  intro Z hz hw
  obtain ⟨he,hs⟩ := chord_bounds m.left.1.2 m.right.1.2 (inside_segment hz)
  obtain ⟨t,ht,rfl⟩ := hz
  have ht' : ‖X + (t : ℂ) * (Y-X) - X‖ = t * ‖Y-X‖ := by
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht.1]
  have h₁ : 0 < ‖X + (t : ℂ) * (Y-X) - X‖ := by
    rw [ht']
    exact mul_pos ht.1 m.dist_pos
  have h₂ : ‖X + (t : ℂ) * (Y-X) - X‖ < ‖Y-X‖ := by
    rw [ht']
    exact mul_lt_of_lt_one_left m.dist_pos ht.2
  refine m.lens u _ hw ?_ h₂ (by linarith)
  linarith only [hs,mul_pos h₁ (sub_pos.mpr h₂),sq_nonneg (1 - ‖X + (t : ℂ) * (Y-X)‖)]

/-- Every minimizing pair is consecutive in label, and the open chord is
strictly on the positive side and hit by the given family. -/
theorem Minimum.forced (m : Minimum A k j X Y) (u : UnitPair A k b s d T) :
    label A k X - label A k 0 = j ∧
    label A k Y - label A k 0 = (j : ℝ) + 1 ∧
    (∀ Z, Inside X Y Z → 0 < k.ρ Z) ∧
    ∃ t ∈ T, Inside X Y (predPoint A t) := by
  obtain ⟨x,rfl⟩ := m.left.1.1
  obtain ⟨y,rfl⟩ := m.right.1.1
  have he := label_sub u (x := x) (y := y)
    (m.left.1.2.trans_lt one_lt_root) (m.right.1.2.trans_lt one_lt_root)
  have hne : branch k x y P ≠ branch k x y (P * A.R) := by
    intro h
    rw [h, sub_self, Int.cast_zero] at he
    linarith [m.left.2,m.right.2]
  have hb := branch_gap_le_one u (x := x) (y := y) (m.clear u)
  have hl : (-1:ℝ) ≤ ((branch k x y P - branch k x y (P * A.R) : ℤ) : ℝ) := by
    exact_mod_cast (abs_le.mp hb).1
  exact ⟨by linarith [m.left.2,m.right.2],by linarith [m.left.2,m.right.2],
    chord_positive_of_clear u hne (m.clear u),exists_prediction_of_branch_ne u hne⟩

theorem exists_forced_cut (u : UnitPair A k b s d T) :
    ∃ (j : ℤ) (X Y : ℂ), Minimum A k j X Y ∧ 0 < ‖Y-X‖ ∧ ‖Y-X‖ ≤ 1 ∧
      (∃ t ∈ T, Inside X Y (predPoint A t)) := by
  obtain ⟨j, hl, hr⟩ := exists_threshold u
  obtain ⟨X,Y,m⟩ := exists_minimum u hl hr
  exact ⟨j,X,Y,m,m.dist_pos,m.short u,(m.forced u).2.2.2⟩

end SquarePeg.DiskLabels
