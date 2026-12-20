import SquarePeg.RunAcute

/-!
# A single one-sided limit already forces both acute readings to vanish

When the second acute reading is nonzero, the two endpoints G and B
are both strictly behind the arc G → A → B. The common-interval
theorem precludes its length in parameter from tending to zero.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test Hull

variable {γ : ℝ → ℂ} {a : Sectors γ} {K : Set Plane} {n : ℤ} {b x y L : ℝ}

private theorem offsets (hn : n ≠ 0) :
    1/2 < |1/4 + (n : ℝ)| ∧ 1/2 < |1/8 - (n : ℝ)| := by
  rcases show n ≤ -1 ∨ 1 ≤ n by omega with t|t
  · have j : (n:ℝ) ≤ -1 := by exact_mod_cast t
    exact ⟨by linarith [neg_le_abs (1/4+(n:ℝ))],by linarith [le_abs_self (1/8-(n:ℝ))]⟩
  have j : (1:ℝ) ≤ n := by exact_mod_cast t
  exact ⟨by linarith [le_abs_self (1/4+(n:ℝ))],by linarith [neg_le_abs (1/8-(n:ℝ))]⟩

theorem both_zero (h : Calibrated a) (cn : IsConnected K) (s : K ⊆ hits a)
    (label : ∀ z ∈ K, Test.G.inside a z = 0 ∧ 0 < Test.G.span a z)
    (lim : ∀ ε : ℝ, 0 < ε → ∃ z ∈ K, 1-ε < Test.G.span a z) :
    ∀ z ∈ K, Test.GV.inside a z = 0 ∧
      a.k.χ (pred γ z) (γ z.2) - a.k.χ (pred γ z) (γ z.1) = 1/4 := by
  obtain ⟨n,f⟩ := second_integer h cn s
  by_cases zero : n = 0
  · intro z m
    have e := (angles h (s m) (label z m).1 (label z m).2).1
    simp only [f z m,zero,Int.cast_zero,add_zero] at e ⊢
    exact ⟨trivial,e⟩
  haveI : ConnectedSpace K := isConnected_iff_connectedSpace.mp cn
  let c := fun z : K => z.val.2 + Test.G.span a z
  let d := fun z : K => z.val.1+1
  let u := fun z : K => z.val.2+1
  have p (z : K) : pred γ z = γ (c z) ∧ c z < d z := position h (s z.property).1 (s z.property).2
  have cc : Continuous c := (continuous_snd.comp continuous_subtype_val).add
    ((angle_data h).2.1.comp_continuous continuous_subtype_val fun z => s z.property)
  have cu : Continuous u := (continuous_snd.comp continuous_subtype_val).add continuous_const
  have inj (l r : ℝ) (e : r-l < 1) : InjOn γ (Icc l r) := by
    intro z hz w hw eq
    rcases lt_trichotomy z w with a|a|a
    · exact (h.ne (sub_pos.mpr a) (by linarith [hz.1,hw.2]) eq).elim
    · exact a
    exact (h.ne (sub_pos.mpr a) (by linarith [hz.2,hw.1]) eq.symm).elim
  have out : Outer γ c u := by
    apply a.k.outer (d := d) h.cont h.periodic inj cc cu
    · intro z
      exact ⟨(p z).2,add_lt_add_right (sub_pos.mp (s z.property).1.1) 1,
        add_lt_add_right (lt_add_of_pos_right _ (label _ z.property).2) 1⟩
    · intro z
      have e := (angles h (s z.property) (label _ z.property).1 (label _ z.property).2).1
      rw [← (p z).1,show γ (u z) = γ z.val.2 from h.periodic _,
        show γ (d z) = γ z.val.1 from h.periodic _,e,f _ z.property]
      exact (offsets zero).1
    intro z
    have e := (angles h (s z.property) (label _ z.property).1 (label _ z.property).2).2
    rw [← (p z).1,show γ (u z) = γ z.val.2 from h.periodic _,
      show γ (d z) = γ z.val.1 from h.periodic _,e,f _ z.property]
    exact (offsets zero).2
  obtain ⟨l,r,e,v⟩ := out.common_interval
  obtain ⟨z,m,t⟩ := lim (r-l) (sub_pos.mpr e)
  obtain ⟨k,j⟩ := v ⟨z,m⟩
  change z.2 + Test.G.span a z < l at k
  change r < z.2+1 at j
  exfalso
  linarith

theorem Whole.indices (w : Whole a b x y L K) (h : Calibrated a) :
    ∀ z ∈ K, Test.GV.inside a z = 0 ∧
      a.k.χ (pred γ z) (γ z.2) - a.k.χ (pred γ z) (γ z.1) = 1/4 := by
  apply both_zero h w.chain.1 w.sub w.label
  intro ε e
  obtain ⟨t,l,r⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num) (sub_lt_self _ e))
  obtain ⟨z,m,f⟩ := w.sweep.spans (show t ∈ Ioo 0 1 from ⟨(max_lt_iff.mp l).1,r⟩)
  exact ⟨z,m,by rw [f]; exact (max_lt_iff.mp l).2⟩

end SquarePeg.SidePasting.Diagonal
