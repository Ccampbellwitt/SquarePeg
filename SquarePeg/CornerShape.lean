import SquarePeg.BandLocalization
import SquarePeg.MeanCorner
import SquarePeg.EndArgument

/-!
# A shape coordinate with two omitted points

The real part is the difference of the products of opposite side lengths.
The imaginary part is the mean of two opposite real turns, centered at
a quarter turn. Neither of the two marked points ±i/4 is attained by
any ordered quadruple. Transport the argument about either marked point
by sliding B toward A. This works without an isotopy of the curve.
-/

noncomputable section
namespace SquarePeg.CornerShape
open Set Real Exchange ChartBundle InvariantFour TurnLabels MeanCorner
  GapContinuation CrossingMask AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {q : Four} {u : ℝ} {S : Set Four}

def corner (D : ChartData γ) (q : Four) : ℂ :=
  ⟨prodDiff q,meanLift D q - 1/4⟩

def pole (u : ℝ) : ℂ := ⟨0,u-1/4⟩

theorem continuous_corner (D : ChartData γ) :
    ContinuousOn (corner D) {q | Ordered γ q} := by
  have c : ContinuousOn (fun q => ((corner D q).re : ℂ) +
      ((corner D q).im : ℂ) * Complex.I) {q | Ordered γ q} :=
    (Complex.continuous_ofReal.comp continuous_prodDiff).continuousOn.add
      ((Complex.continuous_ofReal.comp_continuousOn
        ((continuous_meanLift D).sub continuousOn_const)).mul continuousOn_const)
  simpa only [Complex.re_add_im] using c

theorem corner_rot (D : ChartData γ) (ho : Ordered γ q) :
    corner D (rot q) = -corner D q := by
  apply Complex.ext
  · exact prodDiff_rot q
  · simp only [corner,Complex.neg_im,meanLift_rot D ho]
    ring

theorem avoids (D : ChartData γ) (ho : Ordered γ q) (hu : u = 0 ∨ u = 1/2) :
    corner D q ≠ pole u := by
  intro e
  have hd : prodDiff q = 0 := congrArg Complex.re e
  have he : meanLift D q - 1/4 = u - 1/4 := congrArg Complex.im e
  obtain ⟨hn,hp⟩ := meanLift_ne_endpoints D ho hd
  rcases hu with h|h
  · exact hn (by linarith only [he,h])
  · exact hp (by linarith only [he,h])

theorem corner_ne (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (ho : Ordered γ q) (hm : Midpoint q) : corner D q ≠ 0 := by
  intro e
  have hd : prodDiff q = 0 := congrArg Complex.re e
  have ht : meanLift D q - 1/4 = 0 := congrArg Complex.im e
  exact hn (square_of_mean_quarter D ho hm hd (sub_eq_zero.mp ht))

private theorem collapsed (D : ChartData γ) (ho : Ordered γ q) :
    0 < prodDiff ((q.1.1,q.1.1),q.2) := by
  obtain ⟨a,b,d,c,v,w,z,k,rfl⟩ := ho
  simp only [prodDiff,side,rot,sub_self,norm_zero,zero_mul,sub_zero]
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (D.inj a d (by linarith) (by linarith)).symm))
    (norm_pos_iff.mpr (sub_ne_zero.mpr (D.inj a c (by linarith) k)))

/-- The argument about each pole extends as a real function to all
quadruples after restricting to any compact set of ordered tuples. -/
theorem lift_pole (D : ChartData γ) (cs : IsCompact S)
    (hs : ∀ q ∈ S, Ordered γ q) (hu : u = 0 ∨ u = 1/2) :
    ∃ l : Four → ℝ, Continuous l ∧
      ∀ q ∈ S, Circle.exp (l q) = bearing (corner D q - pole u) := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  obtain ⟨f,cf,h₀,h₁,ord⟩ := OrderedDeformation.contract D
  let j : S × I → Four := fun p => f (p.2,p.1)
  have cj : Continuous j := cf.comp_continuous
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    (fun p => ⟨mem_univ _,hs _ p.1.2⟩)
  have oj (p : S × I) (ht : p.2 ≠ 1) : Ordered γ (j p) := ord _ ht _ (hs _ p.1.2)
  let a := fun p => prodDiff (j p)
  have pos (x : S) : 0 < a (x,1) := by
    change 0 < prodDiff (f (1,x))
    rw [h₁ _ (hs _ x.2)]
    exact collapsed D (hs _ x.2)
  let v := fun p => corner D (j p) - pole u
  have cv : ContinuousOn v {p | p.2 ≠ 1} :=
    ((continuous_corner D).comp cj.continuousOn (fun p h => oj p h)).sub continuousOn_const
  obtain ⟨l,cl,el⟩ := EndArgument.argument a (continuous_prodDiff.comp cj) pos cv
    (fun p ht => sub_ne_zero.mpr (avoids D (oj p ht) hu))
    (fun _ _ => sub_zero _)
  obtain ⟨g,hg⟩ := ContinuousMap.exists_restrict_eq cs.isClosed
    (⟨l,cl⟩ : ContinuousMap S ℝ)
  refine ⟨g,g.continuous,fun q hq => ?_⟩
  have e : g q = l ⟨q,hq⟩ := ContinuousMap.ext_iff.mp hg ⟨q,hq⟩
  rw [e,el]
  change bearing (corner D (f (0,q)) - pole u) = _
  rw [h₀ _ (hs q hq)]

end SquarePeg.CornerShape
end
