import SquarePeg.SixWeights

/-!
# Changing the auxiliary squared lengths

Only perpendicular pairs have to keep their length order.
A homotopy preserves the relative phase obstruction through
all such changes.
-/
noncomputable section
namespace SquarePeg.Six
open Set AlignedIncidence RelativePhase
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

def Same (a b c d : ℝ) : Prop :=
  (a < b ∧ c < d) ∨ (b < a ∧ d < c)

def blend (t : I) (a b : ℝ) : ℝ := (1-(t:ℝ))*a + t*b

theorem blend_lt (t : I) {a b c d : ℝ} (h : a < b) (k : c < d) :
    blend t a c < blend t b d := by
  unfold blend
  have p := t.property
  rcases p.1.eq_or_lt with e|e
  · rw [← e]
    simpa using h
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr p.2))
    (mul_lt_mul_of_pos_left k e)

theorem Same.ne (t : I) {a b c d : ℝ} (h : Same a b c d) :
    blend t a c ≠ blend t b d := by
  rcases h with ⟨l,r⟩ | ⟨l,r⟩
  · exact (blend_lt t l r).ne
  exact (blend_lt t l r).ne'

@[simp] theorem blend_const (t : I) (a : ℝ) : blend t a a = a := by
  unfold blend
  ring

structure Cut (X : Type*) [MetricSpace X] where
  u : X → ℂ
  v : X → ℂ
  a : X → ℝ
  b : X → ℝ
  cu : Continuous u
  cv : Continuous v
  ca : Continuous a
  cb : Continuous b
  hu : ∀ x, ‖u x‖ = 1
  hv : ∀ x, ‖v x‖ = 1
  safe : ∀ x, Safe (u x) (v x) (a x) (b x)
  face : Set X
  merge : ∀ x ∈ face, (u x = 1 ∧ a x = 1) ∨ (v x = 1 ∧ b x = 1)
  parity : NoRoot (fun x => bearing (score (u x) (v x) (a x) (b x))) face

structure Replace (T : Cut X) (c d : X → ℝ) : Prop where
  cc : Continuous c
  cd : Continuous d
  pc : ∀ x, 0 < c x
  pd : ∀ x, 0 < d x
  ma : ∀ x, T.u x = 1 → T.a x = 1 → c x = 1
  mb : ∀ x, T.v x = 1 → T.b x = 1 → d x = 1
  first : ∀ x, T.u x = -1 → Same (T.a x) 1 (c x) 1
  last : ∀ x, T.v x = -1 → Same (T.b x) 1 (d x) 1
  outer : ∀ x, T.u x = -T.v x → Same (T.a x) (T.b x) (c x) (d x)

variable {T : Cut X} {c d : X → ℝ}

theorem Replace.safe (H : Replace T c d) (t : I) (x : X) :
    Safe (T.u x) (T.v x) (blend t (T.a x) (c x)) (blend t (T.b x) (d x)) := by
  constructor
  · simpa using blend_lt t (T.safe x).first (H.pc x)
  · simpa using blend_lt t (T.safe x).last (H.pd x)
  · intro u
    simpa using Same.ne t (H.first x u)
  · intro v
    simpa using Same.ne t (H.last x v)
  · intro e
    exact Same.ne t (H.outer x e)

theorem score_continuous {Y : Type*} [TopologicalSpace Y]
    {u v : Y → ℂ} {a b : Y → ℝ}
    (cu : Continuous u) (cv : Continuous v) (ca : Continuous a) (cb : Continuous b)
    (hu : ∀ x, ‖u x‖ = 1) (hv : ∀ x, ‖v x‖ = 1)
    (s : ∀ x, Safe (u x) (v x) (a x) (b x)) :
    Continuous (fun x => bearing (score (u x) (v x) (a x) (b x))) := by
  have p := (Complex.continuous_ofReal.comp ca).mul cu
  have q := (Complex.continuous_ofReal.comp cb).mul cv
  exact continuous_bearing (((p.add continuous_const).mul (q.add continuous_const)).div
    (p.add q) (fun x => (s x).den (hu x) (hv x))) (fun x => (s x).clear (hu x) (hv x))

def movie (T : Cut X) (c d : X → ℝ) (t : I) (x : X) :=
  bearing (score (T.u x) (T.v x)
    (blend t (T.a x) (c x)) (blend t (T.b x) (d x)))

private theorem blend_cts {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun p : I × X => blend p.1 (a p.2) (b p.2)) := by
  have ct : Continuous (fun p : I × X => (p.1:ℝ)) := continuous_subtype_val.comp continuous_fst
  exact ((continuous_const.sub ct).mul (ha.comp continuous_snd)).add
    (ct.mul (hb.comp continuous_snd))

theorem Replace.motion (H : Replace T c d) :
    Continuous (fun p : I × X => movie T c d p.1 p.2) :=
  score_continuous (T.cu.comp continuous_snd) (T.cv.comp continuous_snd)
    (blend_cts T.ca H.cc) (blend_cts T.cb H.cd) (fun w => T.hu w.2)
    (fun w => T.hv w.2) (fun w => H.safe w.1 w.2)

theorem Replace.merge (H : Replace T c d) (t : I) (x : X) (hx : x ∈ T.face) :
    movie T c d t x = 1 := by
  apply (H.safe t x).face (T.hu x) (T.hv x)
  rcases T.merge x hx with ⟨u,e⟩|⟨v,e⟩
  · exact Or.inl ⟨u,by rw [H.ma x u e,e,blend_const]⟩
  exact Or.inr ⟨v,by rw [H.mb x v e,e,blend_const]⟩

variable [CompactSpace X]

theorem Replace.blocked (H : Replace T c d) : Essential T.face (movie T c d 1) := by
  have e (x : X) : movie T c d 0 x =
      bearing (score (T.u x) (T.v x) (T.a x) (T.b x)) := by simp [movie,blend]
  exact essential_homotopy T.parity.block (fun p : I × X => movie T c d p.1 p.2)
    H.motion 0 1 e (fun x => rfl)
    (fun t x hx => (H.merge t x hx).trans ((H.merge 0 x hx).symm.trans (e x)))


private theorem notOne : Circle.exp Real.pi ≠ 1 := by
  intro e
  have h := congrArg (fun z : Circle => (z : ℂ)) e
  simp [Circle.coe_exp,Complex.exp_pi_mul_I] at h
  have k := congrArg Complex.re h
  norm_num at k

theorem Replace.minus (H : Replace T c d) :
    ∃ x ∉ T.face, movie T c d 1 x = Circle.exp Real.pi := by
  have cF := H.motion.comp (f := fun x : X => ((1:I),x)) (continuous_const.prodMk continuous_id)
  simp only [Function.comp_def] at cF
  obtain ⟨x,hx⟩ := RelativePhase.hit H.blocked cF (H.merge 1) _ notOne
  exact ⟨x,fun m => notOne (hx.symm.trans (H.merge 1 x m)),hx⟩

private theorem endblend (a b : ℝ) : blend 1 a b = b := by simp [blend]

theorem Replace.hit (H : Replace T c d) :
    ∃ x ∉ T.face, Balanced (T.u x) (T.v x) ∧
      ¬ ((c x < 1 ∧ 1 < d x) ∨ (1 < c x ∧ d x < 1)) := by
  obtain ⟨x,hm,hx⟩ := H.minus
  have s := H.safe 1 x
  unfold movie at hx
  rw [endblend,endblend] at s hx
  exact ⟨x,hm,s.negative (T.hu x) (T.hv x) hx⟩

end SquarePeg.Six
