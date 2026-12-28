import SquarePeg.PairedDepthsEarlierStationary

/-! # The negative segments as a compact connected family of physical placements -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {r x H u v w a b s t D : ℝ}

/-- Both gaps are nonpositive and their sum is strictly negative.
There is no assertion on the individual signs of the left and right changes. -/
structure EarlierNegative (f g : ℝ → ℝ) (D : ℝ) (p : DepthTriple) : Prop where
  shift : p.2.1-p.1 = D
  pos : 0 < p.2.2
  depth : p.2.2 < min p.1 p.2.1
  outer : f p.1 + g p.2.1 ≤ p.2.2
  inner : p.2.2 ≤ f (p.1-p.2.2) + g (p.2.1-p.2.2)
  strict : f p.1 + g p.2.1 < f (p.1-p.2.2) + g (p.2.1-p.2.2)

/-- First vary the outer marks together, then hold them fixed and
move the inner marks inwards. -/
def earlierTrace (r x a b u v : ℝ) : Set DepthTriple :=
  (fun z => (r+z,x+z,z)) '' Icc a b ∪ (fun y => (r+u,x+u,u+y)) '' Icc 0 v

theorem EarlierSegments.trace (d : EarlierSegments f g F G r x H a b u v w) :
    IsCompact (earlierTrace r x a b u v) ∧ IsConnected (earlierTrace r x a b u v) ∧
    ∀ p ∈ earlierTrace r x a b u v, EarlierNegative f g (x-r) p ∧
      p.1 < r+H ∧ p.2.1 < x+H := by
  let A := fun z : ℝ => (r+z,x+z,z)
  let B := fun y : ℝ => (r+u,x+u,u+y)
  have ca : Continuous A := by unfold A; fun_prop
  have cb : Continuous B := by unfold B; fun_prop
  have ab := d.lower.2.trans d.upper.1
  have vp := d.move.1
  obtain ⟨vr,vx⟩ := lt_min_iff.mp d.move.2
  have uh := d.upper.1.trans d.upper.2
  have up := d.lower.1.trans d.lower.2
  refine ⟨(isCompact_Icc.image ca).union (isCompact_Icc.image cb),?_,?_⟩
  · exact IsConnected.union ⟨A u,⟨u,⟨d.lower.2.le,d.upper.1.le⟩,rfl⟩,
      0,left_mem_Icc.mpr vp.le,by simp [A,B]⟩
      ((isConnected_Icc ab.le).image A ca.continuousOn)
      ((isConnected_Icc vp.le).image B cb.continuousOn)
  rintro p (⟨z,hz,rfl⟩|⟨y,hy,rfl⟩)
  · have zp := d.lower.1.trans_le hz.1
    have zh := hz.2.trans_lt d.upper.2
    have out : f (r+z) + g (x+z) ≤ z := by
      rcases hz.1.eq_or_lt with eq|l
      · rw [← eq,d.zeroA]
      rcases hz.2.eq_or_lt with eq|m
      · rw [eq,d.zeroB]
      exact (d.deficit z ⟨l,m⟩).le
    have low : z < f (r+z-z)+g (x+z-z) := by
      simpa only [add_sub_cancel_right,d.inner] using zh
    exact ⟨⟨by dsimp; ring,zp,lt_min (by dsimp; linarith) (by dsimp; linarith),
      out,low.le,out.trans_lt low⟩,add_lt_add_left zh _,add_lt_add_left zh _⟩
  have out : f (r+u)+g (x+u) < u+y :=
    (d.deficit u ⟨d.lower.2,d.upper.1⟩).trans_le (le_add_of_nonneg_right hy.1)
  have low : u+y ≤ f (r+u-(u+y))+g (x+u-(u+y)) := by
    rw [show r+u-(u+y) = r-y by ring,show x+u-(u+y) = x-y by ring]
    rcases hy.2.eq_or_lt with eq|l
    · subst y
      exact d.back.ge
    exact (d.inside y ⟨hy.1,l⟩).le
  exact ⟨⟨by dsimp; ring,add_pos_of_pos_of_nonneg up hy.1,
    lt_min (by dsimp; linarith [hy.2]) (by dsimp; linarith [hy.2]),
    out.le,low,out.trans_le low⟩,add_lt_add_left uh _,add_lt_add_left uh _⟩

/-- On this same compact connected family one can prescribe the share of
the outer residual in the sum of the two residuals, even adaptively. -/
theorem EarlierSegments.share (d : EarlierSegments f g F G r x H a b u v w)
    (cf : Continuous f) (cg : Continuous g) (θ : DepthTriple → ℝ)
    (cθ : Continuous θ) (range : ∀ p ∈ earlierTrace r x a b u v, θ p ∈ Icc 0 1) :
    ∃ p ∈ earlierTrace r x a b u v,
      outerGap f g p = θ p * (leftChange f p.1 p.2.1 p.2.2 + rightChange g p.1 p.2.1 p.2.2) := by
  let J := fun p : DepthTriple => outerGap f g p -
    θ p * (leftChange f p.1 p.2.1 p.2.2 + rightChange g p.1 p.2.1 p.2.2)
  have c : Continuous J := by unfold J outerGap leftChange rightChange; fun_prop
  let A := (r+a,x+a,a)
  let B := (r+u,x+u,u+v)
  have ma : A ∈ earlierTrace r x a b u v :=
    Or.inl ⟨a,left_mem_Icc.mpr (d.lower.2.trans d.upper.1).le,rfl⟩
  have mb : B ∈ earlierTrace r x a b u v :=
    Or.inr ⟨v,right_mem_Icc.mpr d.move.1.le,rfl⟩
  have pa : 0 ≤ J A := by
    have p := (d.trace.2.2 _ ma).1.strict
    have l := (range _ ma).1
    dsimp only [A] at p
    unfold J outerGap leftChange rightChange
    dsimp only [A]
    dsimp only [A] at l
    linarith only [d.zeroA,mul_nonneg l (sub_pos.mpr p).le]
  have nb : J B ≤ 0 := by
    have p := (d.trace.2.2 _ mb).1.outer
    have l := (range _ mb).2
    have eq : f (r+u-(u+v)) + g (x+u-(u+v)) = u+v := by
      rw [show r+u-(u+v) = r-v by ring,show x+u-(u+v) = x-v by ring]
      exact d.back
    unfold J outerGap leftChange rightChange
    dsimp only [B] at p l ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr p),
      congrArg (fun z => θ (r+u,x+u,u+v) * z) eq]
  obtain ⟨p,hp,e⟩ := d.trace.2.1.isPreconnected.intermediate_value mb ma c.continuousOn
    (show (0 : ℝ) ∈ Icc (J B) (J A) from ⟨nb,pa⟩)
  exact ⟨p,hp,sub_eq_zero.mp e⟩

end SquarePeg.ArcReturn.PairedDepths
