import SquarePeg.LocalWall
import SquarePeg.RecordTip

/-!
# Localized repeats of vertical chords at a stationary tip

The two projections used to control the arms can be unrelated to the
height test. In particular the wall neighborhood is uniform over all
separating directions. Only records on the respective outward arms
are needed. No global prohibition on repeated vertical chords is assumed.
-/

noncomputable section
namespace SquarePeg.LocalRepeats
open Set Real Exchange ChartBundle InvariantFour TurnLabels TipPatch
  ShortRectangles RectangleLocation LocalWall

variable {γ : ℝ → ℂ} {t r u v : ℝ} {w : ℂ}

/-- Incoming heights are strictly above the tip and outgoing ones below. -/
def Separates (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Prop :=
  w ≠ 0 ∧
  (∀ x ∈ Ioo (t-r) t, (w * γ t).im < (w * γ x).im) ∧
  (∀ x ∈ Ioo t (t+r), (w * γ x).im < (w * γ t).im)

/-- Strict records taken from the tip outwards, stopping at each wall. -/
def Prefix (γ : ℝ → ℂ) (t u v : ℝ) (w : ℂ) : Prop :=
  (∀ x ∈ Ioc u t, (w * γ x).im < (w * γ u).im) ∧
  (∀ x ∈ Ico t v, (w * γ v).im < (w * γ x).im)

def test (w : ℂ) (q : Four) := (w * q.1.1).im - (w * q.1.2).im

/-- Actual ordered long-first rectangle, with both vertices of each
long side on one arm, and with the outer vertices on opposite sides
of their respective walls in the outward coordinates. -/
def Repeat (D : ChartData γ) (t r u v : ℝ) (w : ℂ) : Prop :=
  ∃ a b d c : ℝ, t-r < a ∧ b < t ∧ t < d ∧ c < t+r ∧
    OnArc γ a b d c ∧ Quarters D ((γ a,γ b),(γ d,γ c)) ∧
    (u-a)*(c-v) < 0 ∧
    (w * γ a).re = (w * γ c).re ∧ (w * γ b).re = (w * γ d).re ∧
    (w * γ a).im = (w * γ b).im ∧ (w * γ d).im = (w * γ c).im ∧
    0 < (w * γ a).im - (w * γ c).im ∧
    (w * γ a).im - (w * γ c).im < |(w * γ a).re - (w * γ b).re|

theorem prefix_signs (sep : Separates γ t r w) (hu : u < t) (hv : t < v)
    (rec : Prefix γ t u v w) : Signs γ t r u v (test w) := by
  constructor
  · rintro b d c _ hc ⟨hab,hbd,hdc,_⟩
    apply sub_pos.mpr
    rcases le_or_gt b t with h|h
    · exact rec.1 b ⟨hab,h⟩
    · exact (sep.2.2 b ⟨h,hbd.trans (hdc.trans hc)⟩).trans (rec.1 t ⟨hu,le_rfl⟩)
  · rintro a b d ha _ ⟨hab,hbd,hdc,_,hm,_⟩
    have l : (w * γ v).im < (w * γ d).im := by
      rcases le_or_gt t d with h|h
      · exact rec.2 d ⟨h,hdc⟩
      · exact (rec.2 t ⟨le_rfl,hv⟩).trans (sep.2.1 d ⟨ha.trans (hab.trans hbd),h⟩)
    have e := congrArg (fun z => (w * z).im) hm
    simp only [mul_add, Complex.add_im] at e
    change (w * γ a).im - (w * γ b).im < 0
    linarith only [l,e]

theorem repeat_of_witness {D : ChartData γ} (hs : Straddles γ t r)
    (sep : Separates γ t r w) (hit : Witness D t r u v (test w)) :
    Repeat D t r u v w := by
  obtain ⟨a,b,d,c,ha,hc,h,hq,he,hmix⟩ := hit
  obtain ⟨hat,htc⟩ := hs a b d c ha hc h
  have harc := h
  obtain ⟨hab,hbd,hdc,_,hm,hg⟩ := h
  have e : (w * γ a).im = (w * γ b).im := sub_eq_zero.mp he
  obtain ⟨xac,xbd,ydc,hwid⟩ := RecordTip.horizontal sep.1 hm hg e
  have au := sep.2.1 a ⟨ha,hat⟩
  have cl := sep.2.2 c ⟨htc,hc⟩
  refine ⟨a,b,d,c,ha,?_,?_,hc,harc,hq,hmix,xac,xbd,e,ydc,sub_pos.mpr (cl.trans au),hwid⟩
  · rcases lt_trichotomy b t with l|l|l
    · exact l
    · subst b; exact (au.ne e.symm).elim
    · linarith only [au,e,sep.2.2 b ⟨l,by linarith⟩]
  · rcases lt_trichotomy t d with l|l|l
    · exact l
    · subst d; exact (cl.ne ydc.symm).elim
    · linarith only [cl,ydc,sep.2.1 d ⟨by linarith,l⟩]

/-- The window does not depend on the height direction. The wall
signs can come from records or from a direct test on the rectangles. -/
theorem repeats_of_signs (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Stationary D t) (hr : 0 < r) (hr' : r < 1/4) (hs : Straddles γ t r) :
    ∃ η > (0:ℝ), ∀ u ∈ Ioo (t-η) t, ∀ v ∈ Ioo t (t+η),
      ∀ w : ℂ, Separates γ t r w → Signs γ t r u v (test w) → Repeat D t r u v w := by
  obtain ⟨η,hη,wall⟩ := witness D hn st hr hr' hs
  refine ⟨η,hη,?_⟩
  intro u hu v hv w sep signs
  exact repeat_of_witness hs sep (wall u hu v hv (test w)
    (by unfold test; fun_prop) signs)

/-- Every sufficiently close pair of genuine prefix records forces
an ordered repeat, even if the two arm projections are different. -/
theorem repeats (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Stationary D t) (hr : 0 < r) (hr' : r < 1/4)
    {l k : ℂ}
    (hl : StrictMonoOn (fun s => (l * γ s).re) (Icc (t-r) t))
    (hk : StrictMonoOn (fun s => (k * γ s).re) (Icc t (t+r))) :
    ∃ η > (0:ℝ), η ≤ r ∧ ∀ u ∈ Ioo (t-η) t, ∀ v ∈ Ioo t (t+η),
      ∀ w : ℂ, Separates γ t r w → Prefix γ t u v w → Repeat D t r u v w := by
  obtain ⟨η,hη,wall⟩ := repeats_of_signs D hn st hr hr' (RecordTip.straddles hl hk)
  refine ⟨min η r,lt_min hη hr,min_le_right _ _,?_⟩
  intro u hu v hv w sep rec
  have h := sub_le_sub_left (min_le_left η r) t
  exact wall u ⟨h.trans_lt hu.1,hu.2⟩ v
    ⟨hv.1,hv.2.trans_le (add_le_add_left (min_le_left η r) t)⟩ w sep
    (prefix_signs sep hu.2 hv.1 rec)

theorem exists_prefix (hc : Continuous γ) (hr : 0 < r)
    (sep : Separates γ t r w) {η : ℝ} (he : 0 < η) :
    ∃ u ∈ Ioo (t-η) t, ∃ v ∈ Ioo t (t+η), Prefix γ t u v w := by
  obtain ⟨u,hu,v,hv,l,k⟩ := RecordTip.records_for_height
    (y := fun x => (w * γ x).im) (by fun_prop) hr sep.2.1 sep.2.2 he
  refine ⟨u,hu,v,hv,?_,?_⟩
  · exact fun x hx => l x ⟨hx.1,hx.2.trans_lt (by linarith)⟩
  · exact fun x hx => k x ⟨lt_of_lt_of_le (by linarith) hx.1,hx.2⟩

theorem not_stationary (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hr : 0 < r) (hr' : r < 1/4)
    {l k : ℂ}
    (hl : StrictMonoOn (fun s => (l * γ s).re) (Icc (t-r) t))
    (hk : StrictMonoOn (fun s => (k * γ s).re) (Icc t (t+r)))
    (avoid : ∀ η > (0:ℝ), ∃ u ∈ Ioo (t-η) t, ∃ v ∈ Ioo t (t+η),
      ∃ w : ℂ, Separates γ t r w ∧ Prefix γ t u v w ∧ ¬ Repeat D t r u v w) :
    ¬ Stationary D t := by
  intro st
  obtain ⟨η,hη,_,wall⟩ := repeats D hn st hr hr' hl hk
  obtain ⟨u,hu,v,hv,w,sep,rec,miss⟩ := avoid η hη
  exact miss (wall u hu v hv w sep rec)

end SquarePeg.LocalRepeats
end
