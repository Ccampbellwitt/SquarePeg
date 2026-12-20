import SquarePeg.EncounterMarks

/-!
# Compact coverage by fully marked encounters

One fixed pair of sheets supplies a compact set over a smaller closed
interval in every open interval of the favorable half-band. Proof by
Baire on the real line, with all marks present before taking the cover.
-/
noncomputable section
namespace SquarePeg.Encounter.Frame.Calibrated
open Real Set
open scoped unitInterval

variable {K : Type*} [MetricSpace K] {Γ : ℝ → ℂ} {F : Frame Γ K}
    {H : Set (ℝ × ℝ)} (d : F.Calibrated H) (n : ℤ × ℤ)

def marked : Set (↥(d.readings.fiber n) × Marks) :=
  {x | F.strictMarks x.1.val.val.val x.2 ∧ F.equations x.1.val.val.val x.2}

def base (x : d.marked n) := x.val.1.val.val.val

def ratio (x : d.marked n) := F.relative (d.base n x)

theorem cbase : Continuous (d.base n) :=
  continuous_subtype_val.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))

theorem cratio : Continuous (d.ratio n) := by
  have e : d.ratio n = fun x => ‖F.R (d.base n x)‖ :=
    funext fun x => (F.leg_eq _).symm
  rw [e]
  exact F.cR.norm.comp (d.cbase n)

theorem local_marks [CompactSpace K] (s : Second Γ H) :
    LocallyCompactSpace ↥(d.marked n) := by
  have a : IsOpen F.live := (isOpen_lt F.cb F.cd).inter (isOpen_lt F.cd (F.cb.add continuous_const))
  letI := a.locallyCompactSpace
  letI := (F.order_closed s).1.locallyCompactSpace
  have b : IsClosed d.readings.band := (isClosed_Icc.preimage d.readings.cz.norm).inter
    (isClosed_le (d.readings.cb.mul d.readings.cc.neg) continuous_const)
  letI := b.locallyCompactSpace
  have c : IsOpen (d.readings.fiber n) := d.readings.open_sheet n
  letI := c.locallyCompactSpace
  have p : Continuous (fun x : ↥(d.readings.fiber n) × Marks => x.1.val.val.val) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))
  have h : IsLocallyClosed (d.marked n) :=
    ⟨_,_,F.marks_open p continuous_snd,F.equations_closed p continuous_snd,rfl⟩
  exact h.locallyCompactSpace

def favorable (n : ℤ × ℤ) (r : ℝ) : Prop :=
  r ∈ Icc (√2/2) (√2) ∧ if 0 ≤ n.1 then r ≤ 1 else 1 ≤ r

variable [CompactSpace K] [PreconnectedSpace ↥F.live]

theorem marked_coverage (e : F.Ends H) (s : Second Γ H) :
    ∃ n : ℤ × ℤ, ∀ r, favorable n r → r ∈ range (d.ratio n) := by
  obtain ⟨n,k⟩ := d.scales e s
  refine ⟨n,fun r h => ?_⟩
  obtain ⟨x,o,m,a⟩ := k (fun _ => r) continuous_const (fun _ => h.1)
  obtain ⟨w,w₁,w₂⟩ := F.lift_marks o (a h.2)
  exact ⟨⟨(x,w),w₁,w₂⟩,m⟩

/-- Uniform protection over a closed subinterval, including both
additional marked contacts. The set S may have many components. -/
theorem compact_scales (e : F.Ends H) (s : Second Γ H) :
    ∃ n : ℤ × ℤ, ∀ a b : ℝ, a < b → (∀ r ∈ Ioo a b, favorable n r) →
      ∃ (S : Set ↥(d.marked n)) (u v : ℝ), IsCompact S ∧ u < v ∧
        Icc u v ⊆ Ioo a b ∧ Icc u v ⊆ d.ratio n '' S ∧
        ∀ g : ↥(d.marked n) → ℝ, Continuous g → (∀ x, 0 < g x) →
          ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ S, δ ≤ g x := by
  obtain ⟨n,k⟩ := d.marked_coverage e s
  refine ⟨n,fun a b h m => ?_⟩
  letI := d.local_marks n s
  exact protected_window (d.cratio n) h (fun r hr => k r (m r hr))

end SquarePeg.Encounter.Frame.Calibrated
