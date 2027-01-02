import SquarePeg.CubicalSigns

/-!
# Two connected sign families in one common part of a level set

It is enough for two orderings of a contact problem to share one
equation at the initial time. The finite tags must be locally constant
near the zeros of this equation, even during interpolation of the others.
-/

noncomputable section
namespace SquarePeg.Cubical
open Filter Set CrossingMask
open scoped unitInterval Topology

variable {ι κ : Type*}

def blend (F G : Domain ι → ι → ℝ) (p : TimeBox ι) (i : ι) : ℝ :=
  (1-(p.1 : ℝ))*F p.2 i + (p.1 : ℝ)*G p.2 i

theorem continuous_blend {F G : Domain ι → ι → ℝ} (cf : Continuous F) (cg : Continuous G) :
    Continuous (blend F G) := by
  have h : Continuous (fun p : TimeBox ι => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact continuous_pi (fun i =>
    ((continuous_const.sub h).mul ((continuous_apply i).comp (cf.comp continuous_snd))).add
      (h.mul ((continuous_apply i).comp (cg.comp continuous_snd))))

private theorem strict_mix {u v : ℝ} (t : I) (hu : 0 < u) (hv : 0 < v) :
    0 < (1-(t : ℝ))*u + (t : ℝ)*v := by
  have hl := t.property.1
  have ht := sub_nonneg.mpr t.property.2
  rcases hl.eq_or_lt with h|h
  · rw [← h]; simpa using hu
  exact add_pos_of_nonneg_of_pos (mul_nonneg ht hu.le) (mul_pos h hv)

theorem Strict.blend {F G : Domain ι → ι → ℝ} (hf : Strict F) (hg : Strict G) (t : I) :
    Strict (fun x => Cubical.blend F G (t,x)) := by
  intro i x
  constructor
  · intro h
    have ht := strict_mix t (neg_pos.mpr ((hf i x).1 h)) (neg_pos.mpr ((hg i x).1 h))
    dsimp [Cubical.blend]
    linarith
  · exact fun h => strict_mix t ((hf i x).2 h) ((hg i x).2 h)

namespace Family

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A B : Family ι κ)

omit [Fintype κ] in
theorem shared_total (r : ι)
    (row : ∀ x, A.field (0,x) r = B.field (0,x) r)
    (tags : ∀ x, A.tag (0,x) = B.tag (0,x))
    (stable : ∀ x, A.field (0,x) r = 0 → ∀ᶠ y in 𝓝 x, A.tag (0,y) = A.tag (0,x))
    (k : κ) : ∀ᶠ n : ℕ in atTop, A.total k n = B.total k n := by
  let F (x) := A.field (0,x)
  let G (x) := B.field (0,x)
  let M (p : TimeBox ι) := cell (fun x => A.tag (0,x)) k (fun _ => 1) p.2
  have ch : Continuous (blend F G) := continuous_blend
    (A.cont.comp (continuous_const.prodMk continuous_id))
    (B.cont.comp (continuous_const.prodMk continuous_id))
  have hm (z) (hz : blend F G z = 0) : ∀ᶠ y in 𝓝 z, M y = M z := by
    have hr : A.field (0,z.2) r = 0 := by
      have he : blend F G z r = 0 := congrFun hz r
      dsimp [blend,F,G] at he
      rw [← row] at he
      linarith
    filter_upwards [(continuous_snd.tendsto z).eventually (stable _ hr)] with y hy
    simp only [M,cell,hy]
  have hi (z) (hz : blend F G z = 0) (_ : M z ≠ 0) : Interior z.2 :=
    ((A.strict 0).blend (B.strict 0) z.1).interior hz
  have h₀ : (fun x => blend F G (0,x)) = F := by
    funext x i; simp [blend]
  have h₁ : (fun x => blend F G (1,x)) = G := by
    funext x i; simp [blend]
  filter_upwards [index_homotopy ch hm hi] with n hn
  rw [h₀,h₁] at hn
  unfold total
  simpa only [M,F,G,tags] using hn

/-- Neither a degree hypothesis nor a continuous selection of roots is
needed for the two sign crossings, only the specified face and tag data. -/
theorem shared_signs (r : ι)
    (row : ∀ x, A.field (0,x) r = B.field (0,x) r)
    (tags : ∀ x, A.tag (0,x) = B.tag (0,x))
    (stable : ∀ x, A.field (0,x) r = 0 → ∀ᶠ y in 𝓝 x, A.tag (0,y) = A.tag (0,x))
    (ha : ∀ x, A.field (1,x) = 0 → 0 < A.score (1,x))
    (hb : ∀ x, B.field (1,x) = 0 → B.score (1,x) < 0) :
    ∃ k, (Crosses (A.positiveRoots k) ∨ Crosses (B.positiveRoots k)) ∧
      (Crosses (A.negativeRoots k) ∨ Crosses (B.negativeRoots k)) :=
  A.paired_signs B ha hb (A.shared_total B r row tags stable)

/-- Only the first slice needs to coincide with a longer homotopy.
In particular the tag need not remain available on that homotopy. -/
theorem remote_value (C : Family ι Unit)
    (same : ∀ x, A.field (0,x) = C.field (0,x))
    (score : ∀ x, A.score (0,x) = C.score (0,x))
    (b : Bit) (hb : b = 0 ∨ b = 1)
    (force : ∀ x, C.field (1,x) = 0 → C.positive (1,x) = b) :
    ∀ᶠ n : ℕ in atTop, (∑ k, A.plus k n) = b := by
  filter_upwards [C.end_value b hb force] with n hn
  unfold plus at hn ⊢
  rw [sum_cells] at hn ⊢
  simpa only [positive,same,score] using hn

/-- Local paired-sign test with both signs forced outside the interval
where the common parts of the zero set have been identified. -/
theorem remote_signs (r : ι)
    (row : ∀ x, A.field (0,x) r = B.field (0,x) r)
    (tags : ∀ x, A.tag (0,x) = B.tag (0,x))
    (stable : ∀ x, A.field (0,x) r = 0 → ∀ᶠ y in 𝓝 x, A.tag (0,y) = A.tag (0,x))
    (C D : Family ι Unit)
    (ac : ∀ x, A.field (0,x) = C.field (0,x)) (as' : ∀ x, A.score (0,x) = C.score (0,x))
    (bd : ∀ x, B.field (0,x) = D.field (0,x)) (bs : ∀ x, B.score (0,x) = D.score (0,x))
    (ha : ∀ x, C.field (1,x) = 0 → 0 < C.score (1,x))
    (hb : ∀ x, D.field (1,x) = 0 → D.score (1,x) < 0) :
    ∃ k, (Crosses (A.positiveRoots k) ∨ Crosses (B.positiveRoots k)) ∧
      (Crosses (A.negativeRoots k) ∨ Crosses (B.negativeRoots k)) := by
  have h₁ := A.remote_value C ac as' 1 (.inr rfl) (fun x hx => if_pos (ha x hx))
  have h₂ := B.remote_value D bd bs 0 (.inl rfl) (fun x hx => if_neg (hb x hx).asymm)
  apply A.paired_by_sums B _ (A.shared_total B r row tags stable)
  apply Eventually.frequently
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [h₁,h₂]
  exact one_ne_zero

end Family
end SquarePeg.Cubical
