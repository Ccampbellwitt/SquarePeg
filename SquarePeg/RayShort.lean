import SquarePeg.ShortRectangleFamily

/-! Two disjoint weak-order caps for short gaps and nonpositive diagonal dot product. -/
noncomputable section
namespace SquarePeg.RayShort
open Set Real ChartBundle InvariantFour ShortRectangles DiagonalMeans GapSlice

variable {γ : ℝ → ℂ} {β η : ℝ} {q : Four}

def Short (γ : ℝ → ℂ) (β η : ℝ) (q : Four) : Prop :=
  ∃ a b d c : ℝ, a ≤ b ∧ b ≤ d ∧ d ≤ c ∧ c-a ≤ η ∧
    (b-a)+(c-d) = β ∧ q = ((γ a,γ b),(γ d,γ c))

theorem compact (D : ChartData γ) (β η : ℝ) :
    IsCompact {q | Short γ β η q} := by
  let K := Icc (0:ℝ) 1 ×ˢ (Icc (0:ℝ) η ×ˢ (Icc (0:ℝ) η ×ˢ Icc (0:ℝ) η))
  let f := fun p : ℝ × ℝ × ℝ × ℝ =>
    ((γ p.1,γ (p.1+p.2.1)),(γ (p.1+p.2.2.1),γ (p.1+p.2.2.2)))
  let H := {p : ℝ × ℝ × ℝ × ℝ | p.2.1 ≤ p.2.2.1 ∧
    p.2.2.1 ≤ p.2.2.2 ∧ p.2.1+(p.2.2.2-p.2.2.1) = β}
  have ck : IsCompact K := isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have ch : IsClosed H := by
    unfold H
    simp only [Set.setOf_and]
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter
      ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) continuous_const))
  have cf : Continuous f := by have := D.cont; unfold f; fun_prop
  suffices {q | Short γ β η q} = f '' (K ∩ H) by
    rw [this]
    exact (ck.inter_right ch).image cf
  ext z
  constructor
  · rintro ⟨a,b,d,c,u,v,w,l,e,rfl⟩
    refine ⟨(Int.fract a,b-a,d-a,c-a),⟨?_,?_⟩,?_⟩
    · exact ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
        ⟨by dsimp; linarith,by dsimp; linarith⟩,⟨by dsimp; linarith,by dsimp; linarith⟩,
        ⟨by dsimp; linarith,l⟩⟩
    · exact ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
    · have ha (x : ℝ) : Int.fract a + (x-a) = x - ⌊a⌋ := by unfold Int.fract; ring
      simp only [f,ha]
      simp only [Int.fract,D.calibrated.int_period]
  · rintro ⟨⟨a,b,d,c⟩,⟨⟨_,⟨h,_⟩,_,_,l⟩,u,v,e⟩,rfl⟩
    dsimp at h l u v e
    exact ⟨a,a+b,a+d,a+c,by linarith,by linarith,by linarith,by linarith,by linarith,rfl⟩

private theorem reverse (D : ChartData γ) (hs : η < 1/4)
    {a b x y : ℝ} (u : a ≤ b) (v : b-a ≤ η) (w : x ≤ y) (z : y-x ≤ η)
    (i : γ x = γ b) (j : γ y = γ a) : a = b := by
  by_contra ne
  have ab := lt_of_le_of_ne u ne
  have xy : x < y := lt_of_le_of_ne w (by
    intro e
    subst y
    exact D.inj a b ab (by linarith) (j.symm.trans i))
  have g := D.gap_eq xy (by linarith)
  rw [i,j] at g
  linarith [D.gap_eq ab (by linarith)]

theorem disjoint (D : ChartData γ) (hb : 0 < β) (hs : η < 1/4)
    (h : Short γ β η q) (k : Short γ β η (rot (rot q))) : False := by
  obtain ⟨a,b,d,c,u,v,w,l,e,rfl⟩ := h
  obtain ⟨s,t,p,r,i,j,k,n,_,eq⟩ := k
  simp only [rot,Prod.mk.injEq] at eq
  have ad := reverse D hs (u.trans v) (by linarith) (i.trans j) (by linarith)
    eq.1.1.symm eq.2.1.symm
  have bc := reverse D hs (v.trans w) (by linarith) (j.trans k) (by linarith)
    eq.1.2.symm eq.2.2.symm
  linarith

private theorem diag_bound (u v : ℂ) (h : u.re*v.re + u.im*v.im ≤ 0) :
    ‖u‖ ≤ ‖u-v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith [sq_nonneg v.re,sq_nonneg v.im]

theorem locate (D : ChartData γ) (hη : 0 < η) (hs : η < 1/4) :
    ∃ e > (0:ℝ), ∀ β ∈ Ioo (0:ℝ) e, ∀ q : Four,
      (∃ s p, GapSlice.quad γ s β p = q) ∧ InvariantFour.dot q ≤ 0 →
      Short γ β η q ∨ Short γ β η (rot (rot q)) := by
  obtain ⟨r,hr,far⟩ := gap_floor D (half_pos hη) (by linarith)
  obtain ⟨m,hm,sm⟩ := D.calibrated.small (half_pos hr)
  refine ⟨min m (η/2),lt_min hm (half_pos hη),?_⟩
  rintro β hb _ ⟨⟨s,p,rfl⟩,hd⟩
  obtain ⟨bl,bη⟩ := lt_min_iff.mp hb.2
  have bp := hb.1
  have bn : 0 ≤ 1-β := by linarith
  obtain ⟨g₀,g₁,g₂,g₃⟩ := gaps s β p
  have u := sub_nonneg.mp (le_trans (mul_nonneg bp.le p.1.property.1) g₀.ge)
  have v := sub_nonneg.mp (le_trans (mul_nonneg bn p.2.property.1) g₁.ge)
  have w := sub_nonneg.mp (le_trans (mul_nonneg bp.le (sub_nonneg.mpr p.1.property.2)) g₂.ge)
  have z := sub_nonneg.mp (le_trans (mul_nonneg bn (sub_nonneg.mpr p.2.property.2)) g₃.ge)
  have eq : b s β p-a s β p+(c s β p-d s β p) = β := by rw [g₀,g₂]; ring
  have tiny (x y : ℝ) (h : x ≤ y) (l : y-x < m) : ‖γ y - γ x‖ < r/2 := by
    rcases h.eq_or_lt with h|h
    · subst y; simpa using half_pos hr
    rw [← dist_eq_norm,dist_comm]
    exact sm (x,y) ⟨sub_pos.mpr h,l⟩
  have close : ‖γ (d s β p)-γ (a s β p)‖ < r := by
    apply lt_of_le_of_lt (diag_bound _ _ hd)
    simp only [firstDiag,secondDiag,quad]
    rw [show ∀ A B C D : ℂ, D-A-(C-B) = B-A-(C-D) from by intros; ring]
    exact (norm_sub_le _ _).trans_lt (by
      linarith [tiny _ _ u (by linarith),tiny _ _ w (by linarith)])
  rcases lt_or_ge (d s β p-a s β p) (η/2) with h|h
  · exact Or.inl ⟨_,_,_,_,u,v,w,by linarith,eq,rfl⟩
  have l : 1-η/2 < d s β p-a s β p :=
    lt_of_not_ge (fun t => (not_le.mpr close) (far _ _ ⟨h,t⟩))
  refine Or.inr ⟨d s β p,c s β p,a s β p+1,b s β p+1,w,z,by linarith,
    by linarith,by linarith,?_⟩
  rw [D.periodic, D.periodic]
  rfl

end SquarePeg.RayShort
end
