import SquarePeg.TriangleTracks
import SquarePeg.UpperSweep

/-! In a motion towards the top, the third contact persists up to
a vertical or horizontal base unless the two contacts coincide. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

def EdgeContact (F : Box → ℂ) (d : Box → ℝ) : Set Box :=
  {p | 0 ≤ d p ∧ 0 ≤ (F p).re ∧ (F p).im = 0}

/-- No strict condition is needed where the level meets the boundary. -/
theorem upper_track (F : Box → ℂ) (d : Box → ℝ) (cf : Continuous F) (cd : Continuous d)
    (jump : Changes (fun u => bearing (F (u,0))) 0 1)
    (start : ∀ u, (F (u,0)).re ≤ d (u,0))
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, 0 < d (u,v) → (F (u,v)).im < 0)
    (top : ∀ u, 0 < d (u,1) → (F (u,1)).re < 0) :
    (∃ p, 0 < d p ∧ F p = 0) ∨ Crosses (EdgeContact F d) d := by
  apply or_iff_not_imp_right.mpr
  intro bad
  have ca := Complex.continuous_re.comp cf
  have cb := Complex.continuous_im.comp cf
  have compact : IsCompact (EdgeContact F d) :=
    ((isClosed_le continuous_const cd).inter ((isClosed_le continuous_const ca).inter
      (isClosed_eq cb continuous_const))).isCompact
  obtain ⟨f,cf',one,zero,bin,bnd⟩ := RayEscape.mask compact
    (isClosed_eq cd (continuous_const (y := (0:ℝ))))
    (isClosed_eq (continuous_snd (X := I)) (continuous_const (y := (0:I)))) bad
  let l := fun p => d p - f p * (|d p| + 1)
  have cl : Continuous l := cd.sub (cf'.mul (cd.abs.add continuous_const))
  have le (p) : l p ≤ d p := sub_le_self _ (mul_nonneg (bnd p).1 (by positivity))
  have init (u : I) : (F (u,0)).re ≤ l (u,0) := by
    simpa [l,zero (u,0) rfl] using start u
  let H := fun p => clipped (F p) (l p) 0
  have ch : Continuous H := by
    refine ((Complex.continuous_ofReal.comp (ca.min cl)).add
      ((Complex.continuous_ofReal.comp cb).mul (continuous_const (y := Complex.I)))).congr ?_
    intro p
    apply Complex.ext <;> simp [H,clipped]
  have ini : (fun u => bearing (H (u,0))) = (fun u => bearing (F (u,0))) := by
    funext u
    congr 1
    apply Complex.ext <;> simp [H,clipped,min_eq_left (init u)]
  have im (p) : (H p).im = (F p).im := by simp [H,clipped]
  have key (p : Box) (r : 0 ≤ (H p).re) (i : (H p).im = 0) : 0 < l p := by
    obtain ⟨a,b⟩ := le_min_iff.mp (show 0 ≤ min (F p).re (l p) from r)
    have q := b.trans (le p)
    have hp : p ∈ EdgeContact F d := ⟨q,a,(im p).symm.trans i⟩
    apply lt_of_le_of_ne b
    intro e
    have j := e.symm
    unfold l at j
    rcases bin p hp with t|t
    · rw [t,zero_mul,sub_zero] at j
      exact zero_ne_one (t.symm.trans (one p hp j))
    · rw [t,abs_of_nonneg q] at j
      linarith
  have safe (p : Box) (ex : 0 < d p → (F p).re < 0 ∨ (F p).im < 0) :
      Safe (H p) := by
    apply or_iff_not_imp_left.mpr
    intro n i
    rcases ex ((key p (le_of_not_gt n) i).trans_le (le p)) with h|h
    · exact n ((min_le_left _ _).trans_lt h)
    · exact h.ne ((im p).symm.trans i)
  obtain ⟨u,v,e⟩ := hit H ch (ini.symm ▸ jump)
    (fun u h v => safe _ (fun pos => .inr (ends u h v pos)))
    (fun u => safe _ (fun pos => .inl (top u pos)))
  have r : min (F (u,v)).re (l (u,v)) = 0 := congrArg Complex.re e
  have i : (H (u,v)).im = 0 := congrArg Complex.im e
  have pos := key (u,v) r.ge i
  refine ⟨(u,v),pos.trans_le (le _),Complex.ext ?_ ((im _).symm.trans i)⟩
  rcases le_total (F (u,v)).re (l (u,v)) with h|h
  · rwa [min_eq_left h] at r
  · rw [min_eq_right h] at r
    exact (pos.ne' r).elim

end SquarePeg.GapDeformation
