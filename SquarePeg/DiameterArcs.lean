import SquarePeg.DirectedChordDegree
import SquarePeg.DiameterTilt

/-!
# Opposite arcs through a diameter

Use the two actual arcs of the given embedding. After a direct
similarity they have common endpoints 0 and 1 and no other common
point. Both are parametrized from 0 to 1.
-/

noncomputable section
namespace SquarePeg.Bisector
open Set Real ChordAngle
open scoped unitInterval

structure Arcs (P R : I → ℂ) : Prop where
  cp : Continuous P
  cr : Continuous R
  p0 : P 0 = 0
  p1 : P 1 = 1
  r0 : R 0 = 0
  r1 : R 1 = 1
  joint : ∀ u v, P u = R v → P u = 0 ∨ P u = 1
  bound : ∀ u v, ‖R v - P u‖ ≤ 1

/-- Choose a true diameter, using no regularity of the embedding. -/
theorem diameter {γ : Circle → ℂ} (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ a b : Circle, a ≠ b ∧ ∀ u v, ‖γ v - γ u‖ ≤ ‖γ b - γ a‖ := by
  let f := fun p : Circle × Circle => ‖γ p.2 - γ p.1‖
  have hf : Continuous f := ((hc.comp continuous_snd).sub (hc.comp continuous_fst)).norm
  obtain ⟨⟨a,b⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hf.continuousOn
  refine ⟨a,b,?_,fun u v => show f (u,v) ≤ f (a,b) from hm (mem_univ (u,v))⟩
  intro e
  have h := hm (mem_univ (1,Circle.exp π))
  change ‖γ (Circle.exp π) - γ 1‖ ≤ ‖γ b - γ a‖ at h
  rw [e,sub_self,norm_zero] at h
  exact Circle.exp_pi_ne_one (hin (sub_eq_zero.mp (norm_le_zero_iff.mp h)))

/-- All output points map back to the original Jordan image by z ↦ O+D z. -/
theorem diameter_arcs {γ : Circle → ℂ} (hc : Continuous γ) (hin : Function.Injective γ)
    {a b : Circle} (hne : a ≠ b) (big : ∀ u v, ‖γ v - γ u‖ ≤ ‖γ b - γ a‖) :
    ∃ P R : I → ℂ, Arcs P R ∧
      ∀ z ∈ range P ∪ range R, γ a + (γ b - γ a) * z ∈ range γ := by
  have hd : γ b - γ a ≠ 0 := sub_ne_zero.mpr (hin.ne hne.symm)
  obtain ⟨t,⟨ht,lt⟩,et⟩ := positive_arg (show b / a ≠ 1 by
    intro h; exact hne (div_eq_one.mp h).symm)
  let u := fun s : I => t * s.val
  let v := fun s : I => 2*π - (2*π-t) * s.val
  let G := fun r => (γ (a * Circle.exp r) - γ a) / (γ b - γ a)
  have cg : Continuous G :=
    ((hc.comp (continuous_const.mul Circle.exp.continuous)).sub continuous_const).div_const _
  have h₀ : G 0 = 0 := by simp [G]
  have h₁ : G t = 1 := by simp [G,et,mul_div_cancel,div_self hd]
  let P := G ∘ u
  let R := G ∘ v
  have p0 : P 0 = 0 := by simpa [P,u] using h₀
  have p1 : P 1 = 1 := by simpa [P,u] using h₁
  have r0 : R 0 = 0 := by simp [R,G,v]
  have r1 : R 1 = 1 := by simpa [R,v] using h₁
  refine ⟨P,R,⟨cg.comp (continuous_const.mul continuous_subtype_val),
    cg.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
    p0,p1,r0,r1,?_,?_⟩,?_⟩
  · intro s r e
    have eq : Circle.exp (u s) = Circle.exp (v r) := by
      exact mul_left_cancel (hin (sub_left_injective (b := γ a) ((div_left_inj' hd).mp e)))
    have us : 0 ≤ u s := mul_nonneg ht.le s.property.1
    have ut : u s ≤ t := mul_le_of_le_one_right ht.le s.property.2
    have vr : t ≤ v r := by
      dsimp [v]; linarith [mul_le_of_le_one_right (sub_nonneg.mpr lt.le) r.property.2]
    have vl : v r ≤ 2*π := sub_le_self _ (mul_nonneg (sub_nonneg.mpr lt.le) r.property.1)
    change G (u s) = 0 ∨ G (u s) = 1
    rcases us.eq_or_lt with z|z
    · left; rwa [← z]
    rcases ut.eq_or_lt with z'|z'
    · right; rwa [z']
    exact (apart (z'.trans_le vr) (by linarith) eq.symm).elim
  · intro s r
    change ‖G (v r) - G (u s)‖ ≤ 1
    rw [show G (v r) - G (u s) =
        (γ (a * Circle.exp (v r)) - γ (a * Circle.exp (u s))) / (γ b - γ a) by
      unfold G; ring, norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hd)).mpr (by simpa using big (a * Circle.exp (u s)) (a * Circle.exp (v r)))
  · have mem (s) : γ a + (γ b - γ a) * G s ∈ range γ :=
      ⟨a * Circle.exp s,by unfold G; rw [mul_div_cancel₀ _ hd]; ring⟩
    rintro _ (⟨s,rfl⟩|⟨s,rfl⟩)
    · exact mem (u s)
    · exact mem (v s)

end SquarePeg.Bisector
