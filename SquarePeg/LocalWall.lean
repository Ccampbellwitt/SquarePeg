import SquarePeg.RectangleLocation
import SquarePeg.TipMargins
import SquarePeg.TipWalls

/-!
# A localized obstruction at the site of rectangle collapse

Whenever every local long-first rectangle straddles the exceptional
parameter, a pair of record walls forces a zero strictly between
them in one coordinate and beyond them in the other. The test may
depend on the chosen pair of walls.
-/

noncomputable section
namespace SquarePeg.LocalWall
open Set Real Exchange ChartBundle InvariantFour TurnLabels TipPatch
  ShortRectangles RectangleLocation

variable {γ : ℝ → ℂ} {t r u v : ℝ}

def gap (D : ChartData γ) (X Y : ℂ) :=
  D.χ X Y - D.χ Y X + 1/2

theorem continuous_gap (D : ChartData γ) {f g : Four → ℂ} {S : Set Four}
    (cf : Continuous f) (cg : Continuous g)
    (h : ∀ p ∈ S, f p ∈ range γ ∧ g p ∈ range γ ∧ f p ≠ g p) :
    ContinuousOn (fun p => gap D (f p) (g p)) S := by
  have ff : ContinuousOn (fun p => D.χ (f p) (g p)) S :=
    D.χcont.comp (f := fun p => (f p,g p)) (cf.prodMk cg).continuousOn
      (fun x hx => ⟨D.ext_range (h x hx).1,(h x hx).2⟩)
  have gg : ContinuousOn (fun p => D.χ (g p) (f p)) S :=
    D.χcont.comp (f := fun p => (g p,f p)) (cg.prodMk cf).continuousOn
      (fun x hx => ⟨D.ext_range (h x hx).2.1,(h x hx).1,(h x hx).2.2.symm⟩)
  exact (ff.sub gg).add continuousOn_const

/-- A sign is required only at the specified first and last vertices. -/
def Signs (γ : ℝ → ℂ) (t r u v : ℝ) (f : Four → ℝ) : Prop :=
  (∀ b d c, t-r < u → c < t+r → OnArc γ u b d c →
    0 < f ((γ u,γ b),(γ d,γ c))) ∧
  (∀ a b d, t-r < a → v < t+r → OnArc γ a b d v →
    f ((γ a,γ b),(γ d,γ v)) < 0)

def Witness (D : ChartData γ) (t r u v : ℝ) (f : Four → ℝ) : Prop :=
  ∃ a b d c : ℝ, t-r < a ∧ c < t+r ∧ OnArc γ a b d c ∧
    Quarters D ((γ a,γ b),(γ d,γ c)) ∧
    f ((γ a,γ b),(γ d,γ c)) = 0 ∧ (u-a)*(c-v) < 0

private theorem crossing (D : ChartData γ) (hs : Straddles γ t r)
    {f : Four → ℝ} (cf : ContinuousOn f (Rects γ t r)) (signs : Signs γ t r u v f)
    {S : Set Four} (ks : IsConnected S) (sub : S ⊆ Rects γ t r)
    (hq : ∀ q ∈ S, Quarters D q)
    (small : ∃ a b d c, OnArc γ a b d c ∧ ((γ a,γ b),(γ d,γ c)) ∈ S ∧
      a < t ∧ t < c ∧ u < a ∧ c < v)
    (big : ∃ a b d c, OnArc γ a b d c ∧ ((γ a,γ b),(γ d,γ c)) ∈ S ∧
      a < t ∧ t < c ∧ a < u ∧ v < c) :
    Witness D t r u v f := by
  let X : Four → ℝ := fun q => gap D q.1.1 (γ t) + (u-t)
  let Y : Four → ℝ := fun q => gap D (γ t) q.2.2 + (t-v)
  have cx : ContinuousOn X S := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine continuous_gap D (continuous_fst.comp continuous_fst) continuous_const ?_
    intro p hp
    obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hp
    obtain ⟨l,j⟩ := hs a b d c ha hc h
    exact ⟨mem_range_self _,mem_range_self _,D.inj a t l (j.trans h.2.2.2.1)⟩
  have cy : ContinuousOn Y S := by
    refine ContinuousOn.add ?_ continuousOn_const
    refine continuous_gap D continuous_const (continuous_snd.comp continuous_snd) ?_
    intro p hp
    obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hp
    obtain ⟨l,j⟩ := hs a b d c ha hc h
    exact ⟨mem_range_self _,mem_range_self _,D.inj t c j
      (h.2.2.2.1.trans (add_lt_add_right l 1))⟩
  have evals (a b d c : ℝ) (h : OnArc γ a b d c) (l : a < t) (j : t < c) :
      X ((γ a,γ b),(γ d,γ c)) = u-a ∧
      Y ((γ a,γ b),(γ d,γ c)) = c-v := by
    simp only [X,Y,gap,D.gap_eq l (j.trans h.2.2.2.1),
      D.gap_eq j (h.2.2.2.1.trans (add_lt_add_right l 1))]
    constructor <;> ring
  have left : ∀ p ∈ S, X p = 0 → 0 < f p := by
    intro p hp
    obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hp
    obtain ⟨l,j⟩ := hs _ _ _ _ ha hc h
    rw [(evals _ _ _ _ h l j).1, sub_eq_zero]
    rintro rfl
    exact signs.1 _ _ _ ha hc h
  have right : ∀ p ∈ S, Y p = 0 → f p < 0 := by
    intro p hp
    obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hp
    obtain ⟨l,j⟩ := hs _ _ _ _ ha hc h
    rw [(evals _ _ _ _ h l j).2, sub_eq_zero]
    rintro rfl
    exact signs.2 _ _ _ ha hc h
  have lo : ∃ p ∈ S, X p < 0 ∧ Y p < 0 := by
    obtain ⟨a,b,d,c,h,hp,l,j,e,g⟩ := small
    obtain ⟨ex,ey⟩ := evals _ _ _ _ h l j
    exact ⟨_,hp,ex.trans_lt (sub_neg.mpr e),ey.trans_lt (sub_neg.mpr g)⟩
  have hi : ∃ p ∈ S, 0 < X p ∧ 0 < Y p := by
    obtain ⟨a,b,d,c,h,hp,l,j,e,g⟩ := big
    obtain ⟨ex,ey⟩ := evals _ _ _ _ h l j
    exact ⟨_,hp,(sub_pos.mpr e).trans_eq ex.symm,(sub_pos.mpr g).trans_eq ey.symm⟩
  obtain ⟨p,hp,ef,hxy⟩ := TipWalls.mixed ks cx cy (cf.mono sub) left right lo hi
  obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hp
  obtain ⟨l,j⟩ := hs _ _ _ _ ha hc h
  obtain ⟨ex,ey⟩ := evals _ _ _ _ h l j
  rw [ex,ey] at hxy
  exact ⟨a,b,d,c,ha,hc,h,hq _ hp,ef,hxy⟩

/-- The neighborhood for the two walls is uniform in the test function.
In particular one can tilt a height test after choosing the walls. -/
theorem witness (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Stationary D t) (hr : 0 < r) (hr' : r < 1/4) (hs : Straddles γ t r) :
    ∃ η > (0:ℝ), ∀ u ∈ Ioo (t-η) t, ∀ v ∈ Ioo t (t+η), ∀ f : Four → ℝ,
      ContinuousOn f (Rects γ t r) → Signs γ t r u v f → Witness D t r u v f := by
  obtain ⟨δ,hδ,span⟩ := st (r/2) (half_pos hr)
  obtain ⟨η,hη,big⟩ := TipMargins.big D hn hr hr' hs hδ
  refine ⟨η,hη,?_⟩
  intro u hu v hv f cf signs
  have hρ := lt_min (sub_pos.mpr hu.2) (sub_pos.mpr hv.1)
  obtain ⟨ε,hε,small⟩ := TipMargins.small D hn hr hr' hs hρ
  obtain ⟨S,_,ks,sub,turns,⟨x,hx,hsmall⟩,⟨y,hy,hbig⟩⟩ := span ε hε
  have inc : S ⊆ Rects γ t r := by
    intro p hp
    obtain ⟨a,b,d,c,ha,hc,h,ep⟩ := sub hp
    exact ⟨a,b,d,c,by linarith only [ha,hr],by linarith only [hc,hr],h,ep⟩
  apply crossing D hs cf signs ks inc turns
  · obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hx
    obtain ⟨l,j⟩ := hs a b d c (by linarith only [ha,hr]) (by linarith only [hc,hr]) h
    obtain ⟨al,ch⟩ := small a b d c ha hc h hsmall
    exact ⟨a,b,d,c,h,hx,l,j,by linarith only [al,min_le_left (t-u) (v-t)],
      by linarith only [ch,min_le_right (t-u) (v-t)]⟩
  · obtain ⟨a,b,d,c,ha,hc,h,rfl⟩ := sub hy
    obtain ⟨al,ch⟩ := big a b d c ha hc h hbig
    exact ⟨a,b,d,c,h,hy,(al.trans hu.1).trans hu.2,hv.1.trans (hv.2.trans ch),
      al.trans hu.1,hv.2.trans ch⟩

end SquarePeg.LocalWall
end
