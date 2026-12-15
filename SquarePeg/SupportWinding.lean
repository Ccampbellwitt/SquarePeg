import SquarePeg.SupportRay
import SquarePeg.AlignedIncidence

/-!
# The middle vertex and a supporting disk

Translate the middle vertex of the short arc to zero. Compare the
direction on the opposite long arc with the direction on the closing
chord, using a relative lift at the two common endpoints. At a disk
tangency this obstruction equals the one for the two genuine arcs
viewed from the disk center.
-/

noncomputable section
namespace SquarePeg.Exchange
open RelativePhase AlignedIncidence
open scoped unitInterval ComplexConjugate

def ArcTurn (f g : I → ℂ) (c : ℂ) : Prop :=
  Essential ({0,1} : Set I) (fun s => bearing (f s - c) / bearing (g s - c))

private theorem mix_start (v w : ℂ) : mix v w 0 = v := by simp [mix]
private theorem mix_end (v w : ℂ) : mix v w 1 = w := by simp [mix]
private theorem mix_same (v : ℂ) (s : I) : mix v v s = v := by
  unfold mix
  push_cast
  ring

private theorem mix_cont {X : Type*} [TopologicalSpace X] {v w : X → ℂ} {s : X → I}
    (hv : Continuous v) (hw : Continuous w) (hs : Continuous s) :
    Continuous (fun x => mix (v x) (w x) (s x)) := by
  have ht := continuous_subtype_val.comp hs
  exact ((Complex.continuous_ofReal.comp (continuous_const.sub ht)).mul hv).add
    ((Complex.continuous_ofReal.comp ht).mul hw)

private theorem turn_family {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (f g : T × I → ℂ) (c : T → ℂ) (hf : Continuous f) (hg : Continuous g)
    (hc : Continuous c) (nf : ∀ p, f p ≠ c p.1) (ng : ∀ p, g p ≠ c p.1)
    (h0 : ∀ t, f (t,0) = g (t,0)) (h1 : ∀ t, f (t,1) = g (t,1)) (a b : T) :
    ArcTurn (fun s => f (a,s)) (fun s => g (a,s)) (c a) ↔
    ArcTurn (fun s => f (b,s)) (fun s => g (b,s)) (c b) := by
  let H := phase g f (fun p => c p.1)
  have hh : Continuous H := continuous_phase hg hf (hc.comp continuous_fst) ng nf
  have h (t : T) (s : I) (hs : s ∈ ({0,1} : Set I)) : H (t,s) = 1 := by
    rcases hs with rfl | h
    · simp [H,phase,h0]
    · rw [show s = 1 from h]
      simp [H,phase,h1]
  constructor
  · intro e
    exact essential_homotopy e H hh a b (fun _ => rfl) (fun _ => rfl)
      (fun t s hs => (h t s hs).trans (h a s hs).symm)
  · intro e
    exact essential_homotopy e H hh b a (fun _ => rfl) (fun _ => rfl)
      (fun t s hs => (h t s hs).trans (h b s hs).symm)

/-- The short arc g may pass through the origin. Replace it only after
moving the reference point from zero to the supporting center c. -/
theorem turn_at_support {f g : I → ℂ} {c : ℂ}
    (hf : Continuous f) (hg : Continuous g) (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (nf : ∀ s, f s ≠ 0) (hip : 0 ≤ (f 0 * conj (f 1)).re)
    (hd : ∀ s, ‖c‖ ≤ ‖f s - c‖) (hs : ∀ s, ‖g s‖ < ‖c‖) :
    ArcTurn f (mix (f 0) (f 1)) 0 ↔ ArcTurn f g c := by
  let d := mix (f 0) (f 1)
  have cd : Continuous d := mix_cont continuous_const continuous_const continuous_id
  have hv : ‖f 0‖ < ‖c‖ := h0.symm ▸ hs 0
  have hw : ‖f 1‖ < ‖c‖ := h1.symm ▸ hs 1
  have move := turn_family (T := I) (fun p => f p.2) (fun p => d p.2)
    (fun t => (t.val : ℂ) * c) (hf.comp continuous_snd) (cd.comp continuous_snd)
    ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
    (fun p => support_center_ne (nf p.2) (hd p.2) p.1)
    (fun p => segment_ne_support_ray (nf 0) (nf 1) (hd 0) (hd 1) hip hv hw
      (sub_nonneg.mpr p.2.property.2) p.2.property.1 (sub_add_cancel _ _) p.1.property.1)
    (fun _ => (mix_start _ _).symm) (fun _ => (mix_end _ _).symm) 0 1
  have first : ArcTurn f d 0 ↔ ArcTurn f d c := by simpa using move
  let k := fun p : I × I => mix (d p.2) (g p.2) p.1
  have nk (p : I × I) : k p ≠ c :=
    fun h => (norm_mix_lt (norm_mix_lt hv hw p.2) (hs p.2) p.1).ne (congrArg norm h)
  have replace := turn_family (T := I) (fun p => f p.2) k (fun _ => c)
    (hf.comp continuous_snd) (mix_cont (cd.comp continuous_snd) (hg.comp continuous_snd)
      continuous_fst) continuous_const
    (fun p => by simpa using support_center_ne (nf p.2) (hd p.2) 1) nk
    (fun _ => by simp only [k,d,mix_start,h0,mix_same])
    (fun _ => by simp only [k,d,mix_end,h1,mix_same]) 0 1
  exact first.trans (by simpa only [k,mix_start,mix_end] using replace)

/-- Two support tests on one connected family of long arcs must agree.
The comparison chords of the intervening arcs only need the nonobtuse
angle condition at the origin. -/
theorem supports_agree {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (F : T × I → ℂ) (hF : Continuous F) (hn : ∀ p, F p ≠ 0)
    (hip : ∀ t, 0 ≤ (F (t,0) * conj (F (t,1))).re)
    (a b : T) (g h : I → ℂ) (c d : ℂ)
    (hg : Continuous g) (hh : Continuous h)
    (hg0 : F (a,0) = g 0) (hg1 : F (a,1) = g 1)
    (hh0 : F (b,0) = h 0) (hh1 : F (b,1) = h 1)
    (ha : ∀ s, ‖c‖ ≤ ‖F (a,s) - c‖) (hb : ∀ s, ‖d‖ ≤ ‖F (b,s) - d‖)
    (hs : ∀ s, ‖g s‖ < ‖c‖) (ht : ∀ s, ‖h s‖ < ‖d‖) :
    ArcTurn (fun s => F (a,s)) g c ↔ ArcTurn (fun s => F (b,s)) h d := by
  have hf (t : T) : Continuous (fun s => F (t,s)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have he (s : I) : Continuous (fun p : T × I => F (p.1,s)) :=
    hF.comp (continuous_fst.prodMk continuous_const)
  refine (turn_at_support (hf a) hg hg0 hg1 (fun _ => hn _) (hip a) ha hs).symm.trans ?_
  refine Iff.trans ?_ (turn_at_support (hf b) hh hh0 hh1 (fun _ => hn _) (hip b) hb ht)
  exact turn_family F (fun p => mix (F (p.1,0)) (F (p.1,1)) p.2) (fun _ => 0)
    hF (mix_cont (he 0) (he 1) continuous_snd) continuous_const hn
    (fun p => mix_ne_zero (hn _) (hn _) (hip p.1) p.2)
    (fun _ => (mix_start _ _).symm) (fun _ => (mix_end _ _).symm) a b

end SquarePeg.Exchange
