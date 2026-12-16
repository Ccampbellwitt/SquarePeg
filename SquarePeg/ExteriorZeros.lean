import SquarePeg.GridPassage
import SquarePeg.ExteriorBounds
import SquarePeg.ExteriorFan

/-!
# Exterior triples spanning the two tangent directions

The nonzero lift change is on the *actual* moving side. The only
new variable in the plane is the prospective fourth corner P.
Throughout the sweep the other moving corner C stays on the same
closed gap of the opposite support.
-/

noncomputable section
namespace SquarePeg.Support
open Set Grid SideIndex AlignedIncidence Exchange
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool}
  {n : Circle} {Q : ℂ} {C : I → ℂ} {W : ℝ}

abbrev Mark := ℂ × I

def outward (n : Circle) (Q P : ℂ) : ℂ := (P - Q) / (n : ℂ)

theorem outward_cont (n : Circle) (Q : ℂ) : Continuous (outward n Q) :=
  (continuous_id.sub continuous_const).div_const _

theorem Frame.near_ne (g : Frame γ ρ rev n Q C W)
    {P : ℂ} (out : 0 ≤ depth n (P-Q)) (s : I) : P ≠ C s :=
  fun h => not_le.mpr (g.width s) (h ▸ out)

def sample (rev : Bool) (ρ : ℂ → ℝ) (n : Circle) (Q : ℂ)
    (C : I → ℂ) (R : ℝ) (x : Cube) :=
  test rev ρ (fan n Q R x.1 x.2.1) (C x.2.2)

variable (g : Frame γ ρ rev n Q C W) (d : Defining γ ρ)

include g d in
theorem Frame.sample_cont (R : ℝ) : Continuous (sample rev ρ n Q C R) := by
  have cp : Continuous (fun x : Cube => fan n Q R x.1 x.2.1) :=
    (fan_cont n Q R).comp (continuous_fst.prodMk continuous_snd.fst)
  have cc := g.cont
  have cr := d.cont
  cases rev <;> unfold sample test probe <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

include g d in
theorem Frame.sample_start (miss : ¬ HasCenteredSquare (range γ)) (R : ℝ) (t s : I) :
    sample rev ρ n Q C R (t,0,s) ≠ 0 := by
  simp only [sample,fan_zero]
  exact d.test_ne miss rev g.anchor (g.mark s) (g.near_ne (by simp [depth]) s)

include g d in
theorem Frame.fan_spans (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ R : ℝ, 0 < R ∧ Spans (sample rev ρ n Q C R) 0 1 := by
  obtain ⟨R,hR,far⟩ := g.far_avoid d
  have out (t : I) (ht : t ∈ Ioo (0:I) 1) (r : I) :
      fan n Q R t r = Q ∨ 0 < depth n (fan n Q R t r - Q) := by
    rcases (show (0:I) ≤ r from bot_le).eq_or_lt with e|pos
    · exact .inl (by rw [← e,fan_zero])
    · exact .inr (fan_strict n Q hR ht pos)
  refine ⟨R,hR,Grid.span (g.sample_cont d R) (g.sample_start d miss R)
    (fun t s => far _ s (fan_far n Q hR t))
    (fun t ht r => g.end_avoid d miss g.left (out t ht r))
    (fun t ht r => g.end_avoid d miss g.right (out t ht r)) ?_⟩
  intro t _
  simpa only [sample,fan_zero] using g.change

/-- One compact connected set retains the mark of C at every exterior
zero, with the same orientation at the two tangent ends. -/
structure MarkedZeros (ρ : ℂ → ℝ) (rev : Bool) (n : Circle) (Q : ℂ)
    (C : I → ℂ) (K : Set Mark) : Prop where
  compact : IsCompact K
  conn : IsConnected K
  out : ∀ p ∈ K, 0 ≤ depth n (p.1 - Q)
  zero : ∀ p ∈ K, test rev ρ p.1 (C p.2) = 0
  low : ∃ p ∈ K, depth n (p.1 - Q) = 0 ∧ (outward n Q p.1).im < 0
  high : ∃ p ∈ K, depth n (p.1 - Q) = 0 ∧ 0 < (outward n Q p.1).im

include g d in
theorem Frame.marked_zeros (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ K, MarkedZeros ρ rev n Q C K := by
  obtain ⟨R,hR,S,con,z,⟨a,ha,ea⟩,⟨b,hb,eb⟩⟩ := g.fan_spans d miss
  let f : Cube → Mark := fun x => (fan n Q R x.1 x.2.1,x.2.2)
  have cf : Continuous f := ((fan_cont n Q R).comp
    (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd
  have good : closure S ⊆ {u | sample rev ρ n Q C R u = 0} :=
    closure_minimal z (isClosed_eq (g.sample_cont d R) continuous_const)
  have pos (x : Cube) (hx : x ∈ S) : 0 < x.2.1 := by
    obtain ⟨t,r,s⟩ := x
    change 0 < r
    apply lt_of_le_of_ne bot_le
    intro e
    change (0:I) = r at e
    subst r
    exact g.sample_start d miss R t s (z _ hx)
  have cs : IsConnected S := ⟨⟨a,ha⟩,con⟩
  refine ⟨f '' closure S,isClosed_closure.isCompact.image cf,cs.closure.image _ cf.continuousOn,
    ?_,?_,⟨f a,mem_image_of_mem _ (subset_closure ha),?_⟩,
    ⟨f b,mem_image_of_mem _ (subset_closure hb),?_⟩⟩
  · rintro _ ⟨x,_,rfl⟩
    exact fan_out n Q hR x.1 x.2.1
  · rintro _ ⟨x,hx,rfl⟩
    exact good hx
  · simp only [f,ea]
    exact fan_low n Q hR (pos a ha)
  · simp only [f,eb]
    exact fan_high n Q hR (pos b hb)

end SquarePeg.Support
