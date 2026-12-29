import SquarePeg.TiltedPairs

/-! # Complementary endpoint values on a pair of perpendicular chords

The scalar function on the curve is arbitrary. Extrema need not be unique.
Each chord spans the complementary arcs between the chosen extrema.
-/

noncomputable section
namespace SquarePeg.ScalarChords
open Set Real ChordAngle Bisector Exchange.DiameterTilt
open scoped unitInterval

variable {γ : Circle → ℂ} {a b : Circle} {h : ℂ → ℝ}

theorem arcs (hc : Continuous γ) (hin : Function.Injective γ) (hne : a ≠ b) :
    ∃ P R : I → ℂ, Continuous P ∧ Continuous R ∧
      P 0 = γ a ∧ P 1 = γ b ∧ R 0 = γ a ∧ R 1 = γ b ∧
      (∀ u v, P u = R v → P u = γ a ∨ P u = γ b) ∧
      (∀ t, P t ∈ range γ) ∧ (∀ t, R t ∈ range γ) := by
  obtain ⟨t,⟨ht,lt⟩,et⟩ := positive_arg (show b / a ≠ 1 by
    intro h; exact hne (div_eq_one.mp h).symm)
  let u := fun s : I => t * s.val
  let v := fun s : I => 2*π - (2*π-t) * s.val
  let G := fun r => γ (a * Circle.exp r)
  have cg : Continuous G := hc.comp (continuous_const.mul Circle.exp.continuous)
  have h₀ : G 0 = γ a := by simp [G]
  have h₁ : G t = γ b := by simp [G,et,mul_div_cancel]
  let P := G ∘ u
  let R := G ∘ v
  have p0 : P 0 = γ a := by simpa [P,u] using h₀
  have p1 : P 1 = γ b := by simpa [P,u] using h₁
  have r0 : R 0 = γ a := by simp [R,G,v]
  have r1 : R 1 = γ b := by simpa [R,v] using h₁
  refine ⟨P,R,cg.comp (continuous_const.mul continuous_subtype_val),
    cg.comp (continuous_const.sub (continuous_const.mul continuous_subtype_val)),
    p0,p1,r0,r1,?_,fun _ => mem_range_self _,fun _ => mem_range_self _⟩
  intro s r e
  have eq : Circle.exp (u s) = Circle.exp (v r) := mul_left_cancel (hin e)
  have us : 0 ≤ u s := mul_nonneg ht.le s.property.1
  have ut : u s ≤ t := mul_le_of_le_one_right ht.le s.property.2
  have vr : t ≤ v r := by
    dsimp [v]; linarith [mul_le_of_le_one_right (sub_nonneg.mpr lt.le) r.property.2]
  have vl : v r ≤ 2*π := sub_le_self _ (mul_nonneg (sub_nonneg.mpr lt.le) r.property.1)
  change G (u s) = γ a ∨ G (u s) = γ b
  rcases us.eq_or_lt with z|z
  · left; rwa [← z]
  rcases ut.eq_or_lt with z'|z'
  · right; rwa [z']
  exact (apart (z'.trans_le vr) (by linarith) eq.symm).elim

def Level (γ : Circle → ℂ) (h : ℂ → ℝ) (c : ℝ) (p : Edge) : Prop :=
  p.1 ∈ range γ ∧ p.2 ∈ range γ ∧ 0 < len p ∧ h p.1 + h p.2 = c

theorem cut (hc : Continuous γ) (hin : Function.Injective γ) (ch : Continuous h)
    (lo : ∀ x ∈ range γ, h (γ a) ≤ h x) (hi : ∀ x ∈ range γ, h x ≤ h (γ b))
    (gap : h (γ a) < h (γ b)) :
    ∃ K : Set Edge, IsCompact K ∧ IsConnected K ∧ (γ a,γ b) ∈ K ∧
      ∀ p ∈ K, p.swap ∈ K ∧ Level γ h (h (γ a) + h (γ b)) p := by
  obtain ⟨P,R,cp,cr,p0,p1,r0,r1,joint,mp,mr⟩ := arcs hc hin
    (show a ≠ b by intro e; exact gap.ne (by rw [e]))
  let g := fun p : I × I => (P p.1,R p.2)
  have cg : Continuous g := (cp.comp continuous_fst).prodMk (cr.comp continuous_snd)
  let f := fun p : I × I => h (P p.1) + h (R p.2) - (h (γ a) + h (γ b))
  have cf : Continuous f := ((ch.comp cg.fst).add (ch.comp cg.snd)).sub continuous_const
  have low (p : I × I) (hp : p.1 = 0 ∨ p.2 = 0) : f p ≤ 0 := by
    unfold f
    rcases hp with k|k
    · rw [k,p0]; linarith only [hi _ (mr p.2)]
    · rw [k,r0]; linarith only [hi _ (mp p.1)]
  have high (p : I × I) (hp : p.1 = 1 ∨ p.2 = 1) : 0 ≤ f p := by
    unfold f
    rcases hp with k|k
    · rw [k,p1]; linarith only [lo _ (mr p.2)]
    · rw [k,r1]; linarith only [lo _ (mp p.1)]
  obtain ⟨T,kt,ct,left,right,zero⟩ := rectangle f cf low high
  let A := g '' T
  have ka : IsCompact A := kt.image cg
  have ca : IsConnected A := ct.image _ cg.continuousOn
  have h₀ : (γ a,γ b) ∈ A := ⟨_,left,Prod.ext p0 r1⟩
  have h₁ : (γ b,γ a) ∈ A := ⟨_,right,Prod.ext p1 r0⟩
  have exactA (p : Edge) (hp : p ∈ A) : Level γ h (h (γ a) + h (γ b)) p := by
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := hp
    have eq : h (P u) + h (R v) = _ := sub_eq_zero.mp (zero _ hp)
    refine ⟨mp u,mr v,norm_pos_iff.mpr ?_,eq⟩
    intro e
    have er : R v = P u := sub_eq_zero.mp e
    rw [er] at eq
    rcases joint u v er.symm with z|z <;> rw [z] at eq <;> linarith only [eq,gap]
  refine ⟨A ∪ Prod.swap '' A,ka.union (ka.image continuous_swap),
    ca.union ⟨_,h₀,_,h₁,rfl⟩ (ca.image _ continuous_swap.continuousOn),.inl h₀,?_⟩
  rintro p (hp|⟨q,hq,rfl⟩)
  · exact ⟨.inr ⟨p,hp,rfl⟩,exactA p hp⟩
  · obtain ⟨u,v,w,z⟩ := exactA q hq
    rw [Prod.swap_swap]
    exact ⟨.inl hq,v,u,by rwa [len_swap],(add_comm _ _).trans z⟩

end SquarePeg.ScalarChords
end
