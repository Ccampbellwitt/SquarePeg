import SquarePeg.PairedDepthsJointMass

/-! From the unformalized topological cut condition to cumulative falls
and rises. The two arms are evaluated at one shared shortening distance. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
variable {f g F G V : ℝ → ℝ} {S T k u s t h : ℝ}

def PairedCuts (f g F G : ℝ → ℝ) (S : ℝ) : Prop :=
  ∀ T ∈ Ioc 0 S, ∃ s t h u : ℝ, max s t = T ∧ h < min s t ∧
    0 < u ∧ u ≤ h ∧ h < f s + g t ∧ f (s-h) + g (t-h) = h ∧
    jointMass F G s t u ≤ (u^2-(t-s)^2)/2

/-- Any continuous cumulative budget controlling two independent increments
of the functions on each initial-scale subinterval. Negate both functions
for the downward budget. -/
def CoversRises (f g V : ℝ → ℝ) (S : ℝ) : Prop :=
  ∀ a b i j l r : ℝ, 0 ≤ a → b ≤ S →
    a ≤ i → i ≤ j → j ≤ b → a ≤ l → l ≤ r → r ≤ b →
    (f j-f i) + (g r-g l) ≤ V b - V a

theorem backward_sum (cv : Continuous V) (sp : 0 < S)
    (step : ∀ T ∈ Ioc 0 S, ∃ a ∈ Ico 0 T, k*(T-a) < V T - V a) :
    k*S < V S - V 0 := by
  have cont : Continuous (fun x => V x - k*x) := by fun_prop
  obtain ⟨T,hT,least⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr sp.le)
    cont.continuousOn
  have init : T = 0 := by
    by_contra ne
    obtain ⟨a,ha,drop⟩ := step T ⟨lt_of_le_of_ne hT.1 (Ne.symm ne),hT.2⟩
    have c : V T - k*T ≤ V a - k*a := least ⟨ha.1,ha.2.le.trans hT.2⟩
    linarith only [c,drop]
  subst T
  obtain ⟨a,ha,drop⟩ := step S ⟨sp,le_rfl⟩
  have c : V 0 - k*0 ≤ V a - k*a := least ⟨ha.1,ha.2.le⟩
  linarith only [c,drop]

theorem common_span (s t z : ℝ) :
    max s t - (min s t-z) = z + |t-s| := by
  rcases le_total s t with st | ts
  · rw [max_eq_right st,min_eq_left st,abs_of_nonneg (sub_nonneg.mpr st)]
    ring
  rw [max_eq_left ts,min_eq_right ts,abs_of_nonpos (sub_nonpos.mpr ts)]
  ring

theorem forced_falls (cf : Continuous f) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (kn : 0 ≤ k) (kc : k^2 + 2*k ≤ 1) (sp : 0 < S)
    (cuts : PairedCuts f g F G S) (cv : Continuous V)
    (budget : CoversRises (-f) (-g) V S) :
    k*S < V S - V 0 := by
  apply backward_sum cv sp
  intro T hT
  obtain ⟨s,t,h,u,m,hh,up,uh,o,i,b⟩ := cuts T hT
  subst T
  obtain ⟨z,hz,d,_⟩ := shared_depression cf cg e j kn kc up uh o i b
  have lo := (sub_pos.mpr hh).le
  have ms := min_le_left s t
  have mt := min_le_right s t
  have sm := le_max_left s t
  have tm := le_max_right s t
  have zh := hz.2.trans_le uh
  refine ⟨min s t-h,⟨lo,by linarith [hz.1]⟩,?_⟩
  rw [common_span]
  have bd := budget (min s t-h) (max s t) (s-h) (s-z) (t-h) (t-z)
    lo hT.2 (by linarith) (by linarith) (by linarith [hz.1])
    (by linarith) (by linarith) (by linarith [hz.1])
  simp only [Pi.neg_apply] at bd
  linarith only [bd,d]

end SquarePeg.ArcReturn.PairedDepths
