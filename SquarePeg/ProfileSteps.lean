import SquarePeg.ShiftCrossing

/-!
# Two sets of projected points and the inward step between them

The second coordinates on both sets are positive heights. On the
lower arm this is the negative of the original ordinate. Expressing
the estimates on these compact images avoids any differentiability
or choice of inverse for the abscissa.
-/

noncomputable section
namespace SquarePeg.ProfileSteps
open Set Real Exchange ChartBundle InvariantFour LocalizedSweep
  SectorTip ShiftCrossing ProjectedAngles

abbrev Point := ℝ × ℝ

def upper (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Set Point :=
  (fun s => (X γ t w s,Y γ t w s)) '' Icc (t-r) t

def lower (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Set Point :=
  (fun s => (X γ t w s,-Y γ t w s)) '' Icc t (t+r)

/-- The shift equals the height lost on the first arm. The inner
pair and the outer pair have that same spacing. -/
structure Step (a b d c : Point) : Prop where
  inside : 0 < b.1
  other : 0 < d.1
  high : 0 < b.2
  low : 0 < c.2
  shift₁ : c.1 - a.1 = a.2 - b.2
  shift₂ : d.1 - b.1 = a.2 - b.2
  diff : a.2 - b.2 = d.2 - c.2
  long : a.2 + c.2 < a.1 - b.1

structure Leads (A B : Set Point) (R : ℝ) : Prop where
  compact : IsCompact A
  pos : ∀ a ∈ A, 0 < a.2 → 0 < a.1
  next : ∀ a ∈ A, a.1 ≤ R → 0 < a.2 → ∃ b ∈ A, ∃ d ∈ B, ∃ c ∈ B, Step a b d c

variable {γ : ℝ → ℂ} {t r s a b d c : ℝ} {w : ℂ} {q : Four}

theorem steps (g : Graphs γ t r w) (h : Placed γ t r w q a b d c)
    (pair : b < t ∧ t < d) (eq : shift w q = fall w q) (lt : drop w q < west w q) :
    Step (X γ t w a,Y γ t w a) (X γ t w b,Y γ t w b)
      (X γ t w d,-Y γ t w d) (X γ t w c,-Y γ t w c) ∧
    Step (X γ t w c,-Y γ t w c) (X γ t w d,-Y γ t w d)
      (X γ t w b,Y γ t w b) (X γ t w a,Y γ t w a) := by
  have hb : b ∈ Ico (t-r) t := ⟨h.first.1.trans h.ab.le,pair.1⟩
  have hd : d ∈ Ioc t (t+r) := ⟨pair.2,h.dc.le.trans h.last.2⟩
  refine ⟨⟨g.x_left hb,g.x_right hd,g.above b hb,neg_pos.mpr (g.below c h.last),
    ?_,?_,?_,?_⟩,⟨g.x_right hd,g.x_left hb,neg_pos.mpr (g.below d hd),g.above a h.first,
    ?_,?_,?_,?_⟩⟩
  all_goals
    dsimp only
    linarith only [h.west₁,h.west₂,h.fall₁,h.fall₂,h.shift₁,h.shift₂,h.drop₁,eq,lt]

/-- Every sufficiently small abscissa of either arm admits a step
to a positive abscissa strictly closer to the tip. -/
theorem leads (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) :
    ∃ R > (0:ℝ), Leads (upper γ t r w) (lower γ t r w) R ∧
      Leads (lower γ t r w) (upper γ t r w) R := by
  obtain ⟨s,hs,sr,co⟩ := cone D hn st g hr
  have gs := g.shrink hs sr
  have small := sr.trans_lt hr
  obtain ⟨η,hη,le,all⟩ := paired D hn st gs small co
  have l : t-η ∈ Ico (t-r) t := ⟨sub_le_sub_left (le.trans sr) _,sub_lt_self t hη⟩
  have k : t+η ∈ Ioc t (t+r) := ⟨lt_add_of_pos_right _ hη,add_le_add_left (le.trans sr) _⟩
  have cont := D.cont
  refine ⟨min (X γ t w (t-η)) (X γ t w (t+η)),lt_min (g.x_left l) (g.x_right k),
    ⟨isCompact_Icc.image (by unfold X Y; fun_prop),?_,?_⟩,
    ⟨isCompact_Icc.image (by unfold X Y; fun_prop),?_,?_⟩⟩
  · rintro _ ⟨a,ha,rfl⟩ e
    exact g.x_left ⟨ha.1,ha.2.lt_of_ne (by rintro rfl; simp [Y] at e)⟩
  · rintro _ ⟨a,ha,rfl⟩ x y
    have at' := ha.2.lt_of_ne (by rintro rfl; simp [Y] at y)
    have left : t-η ≤ a := by
      by_contra! bad
      exact (g.left ha (Ico_subset_Icc_self l) bad).not_le (x.trans (min_le_left _ _))
    obtain ⟨S,loc,sp,assign⟩ := all (t-a) (sub_pos.mpr at')
    obtain ⟨p,hp,b,d,c,h⟩ := hit_left gs small loc sp (a := a)
      ⟨le_rfl,by linarith only [left]⟩
    have bd := assign p hp a b d c h
    have ok := steps gs h bd (loc.data hp).1 (loc.data hp).2
    exact ⟨_,⟨b,⟨ha.1.trans h.ab.le,bd.1.le⟩,rfl⟩,
      _,⟨d,⟨bd.2.le,by linarith only [h.dc,h.last.2,sr]⟩,rfl⟩,
      _,⟨c,⟨h.last.1.le,by linarith only [h.last.2,sr]⟩,rfl⟩,ok.1⟩
  · rintro _ ⟨c,hc,rfl⟩ e
    exact g.x_right ⟨hc.1.lt_of_ne (by rintro rfl; simp [Y] at e),hc.2⟩
  · rintro _ ⟨c,hc,rfl⟩ x y
    have ct := hc.1.lt_of_ne (by rintro rfl; simp [Y] at y)
    have right : c ≤ t+η := by
      by_contra! bad
      exact (g.right (Ioc_subset_Icc_self k) hc bad).not_le (x.trans (min_le_right _ _))
    obtain ⟨S,loc,sp,assign⟩ := all (c-t) (sub_pos.mpr ct)
    obtain ⟨p,hp,a,b,d,h⟩ := hit_right gs small loc sp (c := c)
      ⟨le_rfl,by linarith only [right]⟩
    have bd := assign p hp a b d c h
    have ok := steps gs h bd (loc.data hp).1 (loc.data hp).2
    exact ⟨_,⟨d,⟨bd.2.le,h.dc.le.trans hc.2⟩,rfl⟩,
      _,⟨b,⟨by linarith only [h.first.1,h.ab,sr],bd.1.le⟩,rfl⟩,
      _,⟨a,⟨by linarith only [h.first.1,sr],h.first.2.le⟩,rfl⟩,ok.2⟩

end SquarePeg.ProfileSteps
end
