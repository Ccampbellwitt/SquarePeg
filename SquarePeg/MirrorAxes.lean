import SquarePeg.MirrorDeck

/-!
# Crossing a reversed image of the complementary arc

The endpoint contributions are tested in the plane of the lifted
loop. Both intersections must occur at open parameters.
-/
noncomputable section
namespace SquarePeg.Mirror
open Set Real
open scoped ComplexConjugate unitInterval

def Reverses (f g : ℂ → ℂ) : Prop := Continuous f ∧
  (∀ u v, u = f v → g u = v) ∧
  ∀ (v : I → ℂ) (q : ℂ), Continuous v → g q ∉ range v →
    change (fun t => q - f (v t)) = -around v (g q)

def glide (k : ℝ) (z : ℂ) : ℂ := conj z + k

def reflect (k : ℝ) (z : ℂ) : ℂ := k - conj z

theorem rev_glide (k : ℝ) : Reverses (glide k) (glide (-k)) := by
  refine ⟨Complex.continuous_conj.add continuous_const,?_,?_⟩
  · rintro _ v rfl
    simp [glide]
  intro v q cv m
  have h : Clear (fun t => v t - glide (-k) q) :=
    ⟨cv.sub continuous_const,fun t => sub_ne_zero.mpr fun e => m ⟨t,e⟩⟩
  have e : (fun t => q - glide k (v t)) = fun t => -conj (v t - glide (-k) q) := by
    funext t
    simp [glide]
    ring
  rw [e]
  exact h.neg_star

theorem rev_reflect (k : ℝ) : Reverses (reflect k) (reflect k) := by
  refine ⟨continuous_const.sub Complex.continuous_conj,?_,?_⟩
  · rintro _ v rfl
    simp [reflect]
  intro v q cv m
  have h : Clear (fun t => v t - reflect k q) :=
    ⟨cv.sub continuous_const,fun t => sub_ne_zero.mpr fun e => m ⟨t,e⟩⟩
  have e : (fun t => q - reflect k (v t)) = fun t => conj (v t - reflect k q) := by
    funext t
    simp [reflect]
    ring
  rw [e]
  exact h.star

namespace Loop
variable (T : Loop)

def Meets (f : ℂ → ℂ) := ∃ s ∈ Ioo (0:I) 1, ∃ t ∈ Ioo (0:I) 1, T.U s = f (T.V t)

theorem test {f g : ℂ → ℂ} (r : Reverses f g)
    (fe : f (T.U 1) ∉ T.trace) (fa : f (T.U 0) ∉ T.trace)
    (ge : g (T.U 1) ∉ T.trace) (ga : g (T.U 0) ∉ T.trace)
    (z : T.total (g (T.U 1)) = T.total (g (T.U 0))) (d : ¬T.Meets f) :
    around T.U (f (T.U 1)) + around T.U (g (T.U 1)) =
    around T.U (f (T.U 0)) + around T.U (g (T.U 0)) := by
  let h := fun p : I × I => T.U p.1 - f (T.V p.2)
  have ch : Continuous h := (T.cu.comp continuous_fst).sub (r.1.comp (T.cv.comp continuous_snd))
  have nh (p : I × I) : h p ≠ 0 := by
    intro w
    have e : T.U p.1 = f (T.V p.2) := sub_eq_zero.mp w
    refine d ⟨p.1,⟨lt_of_le_of_ne bot_le ?_,lt_of_le_of_ne le_top ?_⟩,
      p.2,⟨lt_of_le_of_ne bot_le ?_,lt_of_le_of_ne le_top ?_⟩,e⟩
    · intro m
      change (0:I) = p.1 at m
      exact ga (.inr ⟨p.2,(r.2.1 _ _ (m.symm ▸ e)).symm⟩)
    · intro m
      change p.1 = (1:I) at m
      exact ge (.inr ⟨p.2,(r.2.1 _ _ (m ▸ e)).symm⟩)
    · intro m
      change (0:I) = p.2 at m
      rw [← m,T.start] at e
      exact fe (.inl ⟨_,e⟩)
    intro m
    change p.2 = (1:I) at m
    rw [m,T.finish] at e
    exact fa (.inl ⟨_,e⟩)
  have e := rectangle ch nh
  dsimp only [h] at e
  rw [T.start,T.finish,r.2.2 _ _ T.cv (fun p => ge (.inr p)),
      r.2.2 _ _ T.cv (fun p => ga (.inr p))] at e
  unfold total around at z
  unfold around at e ⊢
  linarith

end Loop
end SquarePeg.Mirror
