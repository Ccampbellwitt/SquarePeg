import SquarePeg.GridCube

/-!
# Uniform locality of angular cancellation on a cube

At a zero the sign of a continuous separator is locally constant.
Away from the zero set, sufficiently small faces have zero curl.
Compactness permits a single mesh for both alternatives.
-/

noncomputable section
namespace SquarePeg.Grid
open Set Metric
open scoped unitInterval

private def Middle (x : Cube) : Prop :=
  x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1

private theorem open_middle : IsOpen {x : Cube | Middle x} :=
  ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
    ((isOpen_ne.preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_ne.preimage (continuous_snd.comp continuous_snd)).inter
        (isOpen_ne.preimage (continuous_snd.comp continuous_snd)))))

theorem uniform_local {G : Cube → ℂ} {h : Cube → ℝ} (cg : Continuous G)
    (ch : Continuous h)
    (nz : ∀ x, G x = 0 → x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1)
    (sep : ∀ x, G x = 0 → h x ≠ 0 ∧ (x.1 = 0 → h x < 0) ∧ (x.1 = 1 → 0 < h x)) :
    ∃ δ : ℝ, 0 < δ ∧ CubeLocal G h δ := by
  let good := fun U : Set Cube =>
    (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
      (delta (G b) (G d) - delta (G a) (G c)) -
      (delta (G c) (G d) - delta (G a) (G b)) = 0) ∨
    (∀ x ∈ U, Middle x ∧ x.1 ≠ 1 ∧ h x < 0) ∨
    (∀ x ∈ U, Middle x ∧ x.1 ≠ 0 ∧ 0 < h x)
  let cover := {U | IsOpen U ∧ good U}
  have full : (univ : Set Cube) ⊆ ⋃₀ cover := by
    intro x _
    by_cases hx : G x = 0
    · obtain ⟨ne,left,right⟩ := sep x hx
      rcases lt_or_gt_of_ne ne with neg|pos
      · refine mem_sUnion.mpr ⟨{y | Middle y ∧ y.1 ≠ 1 ∧ h y < 0},⟨?_,.inr (.inl
          (fun _ hy => hy))⟩,nz x hx,fun e => neg.asymm (right e),neg⟩
        exact open_middle.inter ((isOpen_ne.preimage continuous_fst).inter
          (isOpen_lt ch continuous_const))
      · refine mem_sUnion.mpr ⟨{y | Middle y ∧ y.1 ≠ 0 ∧ 0 < h y},⟨?_,.inr (.inr
          (fun _ hy => hy))⟩,nz x hx,fun e => pos.asymm (left e),pos⟩
        exact open_middle.inter ((isOpen_ne.preimage continuous_fst).inter
          (isOpen_lt continuous_const ch))
    obtain ⟨r,hr,local0⟩ := delta_curl hx
    exact mem_sUnion.mpr ⟨G ⁻¹' ball (G x) r,⟨isOpen_ball.preimage cg,.inl
      (fun a ha b hb c hc d hd => local0 _ _ _ _ ha hb hc hd)⟩,mem_ball_self hr⟩
  obtain ⟨δ,hδ,small⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ
    (fun _ hU => hU.1) full
  refine ⟨δ,hδ,fun x => ?_⟩
  obtain ⟨U,hU,sub⟩ := small x (mem_univ x)
  have hx := sub (mem_ball_self hδ)
  rcases hU.2 with curl|neg|pos
  · exact .inl (fun a b c d ha hb hc hd => curl a (sub ha) b (sub hb) c (sub hc) d (sub hd))
  · obtain ⟨⟨a,b,c,d⟩,ne,lt⟩ := neg x hx
    exact .inr ⟨fun y hy => iff_of_true (neg y (sub hy)).2.2 lt,
      a,b,c,d,fun _ => lt,fun e => (ne e).elim⟩
  · obtain ⟨⟨a,b,c,d⟩,ne,lt⟩ := pos x hx
    exact .inr ⟨fun y hy => iff_of_false (pos y (sub hy)).2.2.asymm lt.asymm,
      a,b,c,d,fun e => (ne e).elim,fun _ => lt.asymm⟩

end SquarePeg.Grid
