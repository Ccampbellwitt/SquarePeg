import SquarePeg.SectorSquare
import SquarePeg.DropCost

/-!
# Square Peg with one-sided peak and cumulative drop tests

The two heights can both be of smaller order than the abscissa.
Any sequence of violated necessary inequalities approaching zero
rules out the graph tip as the stationary point. The tested arm
and the test itself may vary from one scale to the next.
-/

noncomputable section
namespace SquarePeg.PeakSquare
open Set Real Exchange ChartBundle InvariantFour JordanChart PolygonChart
  SectorTip LocalizedSweep ProfileSteps ProfilePeaks DropCost

variable {A B : Set ProfileSteps.Point} {R X : ℝ} {γ : ℝ → ℂ} {t : ℝ}

/-- Each disjunct uses just one scale. P and Q are upper bounds
for the two positive heights up to X. -/
def Violation (A B : Set ProfileSteps.Point) (X : ℝ) : Prop :=
  ∃ a ∈ A, a.1 ≤ X ∧ 0 < a.2 ∧
    ((∃ Q, Cap B X Q ∧
      (2 * Q * a.1 ≤ a.2^2 + Q * a.2 ∨
       ∃ n : ℕ, a.1 ≤ (n:ℝ) * a.2 - n * (n-1:ℝ) * Q / 2)) ∨
     ∃ P G, Cap A X P ∧ Cost B (X+P) G ∧
      (2 * G (X+P) ≤ a.2^2 ∨
       (∃ J, (∀ m ∈ Icc (0:ℝ) P, G (X+m) ≤ G X + m*J) ∧ 2 * G X + J^2 < a.2^2) ∨
       (Record A a ∧ ∀ m ∈ Ioo (0:ℝ) a.2, 2 * G (a.1+m) < a.2^2 + m^2)))

theorem valid (f : Leads A B R) (hx : X ≤ R) : ¬ Violation A B X := by
  rintro ⟨a,ha,le,hp,⟨Q,hq,bad|⟨n,bad⟩⟩|⟨P,G,hc,g,bad|⟨J,tail,bad⟩|⟨r,bad⟩⟩⟩
  · exact (quadratic f hx hq a ha le hp).not_le bad
  · exact (discrete f hx hq n a ha le hp).not_le bad
  · exact (bound f hx hc g ha le hp).not_le bad
  · exact bad.not_le (truncated f hx hc g tail ha le hp)
  · obtain ⟨m,hm,k⟩ := excess f hx hc g r le
    exact (bad m hm).not_le k

def Tip (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ r < (1/4:ℝ), ∃ w, Graphs γ t r w ∧
    ∀ R > (0:ℝ), ∃ X ∈ Ioc (0:ℝ) R,
      Violation (upper γ t r w) (lower γ t r w) X ∨
      Violation (lower γ t r w) (upper γ t r w) X

def Local (γ : ℝ → ℂ) (t : ℝ) : Prop :=
  SectorSquare.Local γ t ∨ Tip γ t ∨ Tip (reverse γ) (1-t)

theorem reversed (h : Local γ (1-t)) : Local (reverse γ) t := by
  rcases h with h|h|h
  · exact Or.inl (SectorSquare.reversed h)
  · right; right
    have e : reverse (reverse γ) = γ := by funext x; simp [reverse]
    rwa [e]
  · exact Or.inr (Or.inl (by simpa using h))

theorem exclude (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ)) (st : Site D t)
    (h : Local γ t) : False := by
  rcases h with h|⟨r,hr,w,g,e⟩|⟨r,_,w,g,_⟩
  · exact SectorSquare.exclude D hn st h
  · obtain ⟨R,hR,l,k⟩ := leads D hn st g hr
    obtain ⟨X,hx,bad⟩ := e R hR
    exact bad.elim (valid l hx.2) (valid k hx.2)
  · exact SectorSquare.flipped D hn st g

theorem from_chart (D : ChartData γ) (h : ∀ t, Local γ t) :
    HasCenteredSquare (range γ) := by
  by_contra hn
  obtain ⟨t,st⟩ := site D hn
  exact exclude D hn st (h t)

theorem square (hc : Continuous γ) (hp : Function.Periodic γ 1)
    (hi : ∀ u v : ℝ, u < v → v < u + 1 → γ u ≠ γ v)
    (h : ∀ t, Local γ t) : HasCenteredSquare (range γ) := by
  rcases oriented_chart hc hp hi with ⟨⟨D⟩⟩|⟨⟨D⟩⟩
  · exact from_chart D h
  · rw [← range_reverse γ]
    exact from_chart D (fun t => reversed (h (1-t)))

/-- A geometric statement for embeddings of the circle. -/
theorem square_circle {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ)
    (h : ∀ t, Local (fun s => Γ (Circle.exp (2 * π * s))) t) :
    HasCenteredSquare (range Γ) := by
  let g : ℝ → ℂ := fun t => Γ (Circle.exp (2 * π * t))
  obtain ⟨D⟩ := chartData_unitCircle
  have cg : Continuous g :=
    hc.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have pg : Function.Periodic g 1 := by
    intro t
    simp [g,mul_add,Circle.exp_add,Circle.exp_two_pi]
  have ig : ∀ u v : ℝ, u < v → v < u + 1 → g u ≠ g v := by
    intro u v hu hv e
    exact D.inj u v hu hv (congrArg (fun z : Circle => (z : ℂ)) (hi e))
  obtain ⟨o,v,nz,⟨a,ha⟩,⟨b,hb⟩,⟨c,hd⟩,⟨d,he⟩⟩ := square cg pg ig h
  exact ⟨o,v,nz,⟨_,ha⟩,⟨_,hb⟩,⟨_,hd⟩,_,he⟩

end SquarePeg.PeakSquare
end
