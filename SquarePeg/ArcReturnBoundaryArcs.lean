import SquarePeg.ArcReturnCornerOrder

/-! Cutting a Jordan parametrization at two specified parameters. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

theorem rot_reaches (x y : Circle) (ne : y ≠ x) :
    ∃ t ∈ Ioo (0:ℝ) 1, rot x t = y := by
  let a := ((↑(y/x):ℂ).arg)/(2*π)
  have e : rot x a = y := by
    unfold rot a
    rw [mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg, mul_div_cancel]
  have b : rot x (Int.fract a) = y := by
    have j : Circle.exp (2*π*(↑⌊a⌋:ℝ)) = 1 :=
      Circle.exp_eq_one.mpr ⟨_,mul_comm _ _⟩
    have k : rot x (Int.fract a + ↑⌊a⌋) = y := by rw [Int.fract_add_floor,e]
    rwa [rot_add,rot,j,mul_one] at k
  have h : 0 < Int.fract a := lt_of_le_of_ne (Int.fract_nonneg _) (fun l => by
    rw [← l,rot_zero] at b
    exact ne b.symm)
  exact ⟨_,⟨h,Int.fract_lt_one a⟩,b⟩

theorem rot_apart (x : Circle) {s t : ℝ} (h : s < t) (g : t-s < 1) :
    rot x s ≠ rot x t := by
  have k := rot_ne (rot x s) (show t-s ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr h,g⟩)
  rw [← rot_add,add_sub_cancel] at k
  exact k.symm

def ApartArcs (G : Set ℂ) (X Z V Y : ℂ) :=
  ∃ A B : Set ℂ, IsCompact A ∧ IsConnected A ∧ IsCompact B ∧ IsConnected B ∧
    X ∈ A ∧ Z ∈ A ∧ V ∈ B ∧ Y ∈ B ∧ A ⊆ G ∧ B ⊆ G ∧ ∀ P ∈ B, P ∉ A

theorem make_apart {G : Set ℂ} {X Z V Y : ℂ} {A : Set ℂ} {g : ℝ → ℂ}
    {s t : ℝ} (cg : Continuous g) (sub : ∀ r, g r ∈ G) (asub : A ⊆ G)
    (ca : IsCompact A) (na : IsConnected A) (x : X ∈ A) (z : Z ∈ A)
    (clear : ∀ r ∈ Ioo s t, g r ∉ A) (v : V ∈ g '' Ioo s t) (y : Y ∈ g '' Ioo s t) :
    ApartArcs G X Z V Y := by
  obtain ⟨a,ha,rfl⟩ := v
  obtain ⟨b,hb,rfl⟩ := y
  have con : IsConnected (uIcc a b) := isConnected_Icc min_le_max
  refine ⟨A,g '' uIcc a b,ca,na,isCompact_uIcc.image cg,con.image _ cg.continuousOn,
    x,z,⟨_,left_mem_uIcc,rfl⟩,⟨_,right_mem_uIcc,rfl⟩,asub,?_,?_⟩
  · rintro _ ⟨r,_,rfl⟩
    exact sub r
  rintro _ ⟨r,hr,rfl⟩
  exact clear r (ordConnected_Ioo.uIcc_subset ha hb hr)

theorem two_arcs {γ : Circle → ℂ} (c : Continuous γ) (inj : Function.Injective γ)
    {X Z : ℂ} (hx : X ∈ range γ) (hz : Z ∈ range γ) (xz : X ≠ Z) :
    ∃ f : ℂ → ℝ, Continuous f ∧
      (∀ T ∈ range γ, f T = 0 → T = X ∨ T = Z) ∧
      (∀ V ∈ range γ, V ≠ X → V ≠ Z → ∀ Y ∈ range γ, Y ≠ X → Y ≠ Z →
        f V * f Y < 0 ∨ ApartArcs (range γ) X Z V Y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨t,⟨tp,th⟩,endp⟩ := rot_reaches x z (fun e => xz (congrArg γ e.symm))
  let g : ℝ → ℂ := fun r => γ (rot x r)
  have cg : Continuous g := c.comp (rot_c continuous_const continuous_id)
  have sub (r : ℝ) : g r ∈ range γ := mem_range_self _
  have g0 : g 0 = γ x := by simp [g]
  have g1 : g 1 = γ x := by simp [g,rot,Circle.exp_two_pi]
  have gt : g t = γ z := congrArg γ endp
  let L := g '' Icc 0 t
  let R := g '' Icc t 1
  have cl : IsCompact L := isCompact_Icc.image cg
  have cr : IsCompact R := isCompact_Icc.image cg
  have nl : IsConnected L := (isConnected_Icc tp.le).image _ cg.continuousOn
  have nr : IsConnected R := (isConnected_Icc th.le).image _ cg.continuousOn
  have sl : L ⊆ range γ := by rintro _ ⟨r,_,rfl⟩; exact sub r
  have sr : R ⊆ range γ := by rintro _ ⟨r,_,rfl⟩; exact sub r
  have xl : γ x ∈ L := ⟨0,⟨le_rfl,tp.le⟩,g0⟩
  have xr : γ x ∈ R := ⟨1,⟨th.le,le_rfl⟩,g1⟩
  have zl : γ z ∈ L := ⟨t,⟨tp.le,le_rfl⟩,gt⟩
  have zr : γ z ∈ R := ⟨t,⟨le_rfl,th.le⟩,gt⟩
  have offl (r : ℝ) (hr : r ∈ Ioo 0 t) : g r ∉ R := by
    rintro ⟨s,hs,e⟩
    exact rot_apart x (hr.2.trans_le hs.1) (by linarith [hs.2,hr.1]) (inj e.symm)
  have offr (r : ℝ) (hr : r ∈ Ioo t 1) : g r ∉ L := by
    rintro ⟨s,hs,e⟩
    exact rot_apart x (hs.2.trans_lt hr.1) (by linarith [hs.1,hr.2]) (inj e)
  let f := fun P : ℂ => Metric.infDist P L - Metric.infDist P R
  have cf : Continuous f := (Metric.continuous_infDist_pt L).sub (Metric.continuous_infDist_pt R)
  have sign (P : ℂ) (h : P ∈ range γ) (a : P ≠ γ x) (b : P ≠ γ z) :
      (P ∈ g '' Ioo 0 t ∧ f P < 0) ∨ (P ∈ g '' Ioo t 1 ∧ 0 < f P) := by
    obtain ⟨p,rfl⟩ := h
    obtain ⟨r,hr,eq⟩ := rot_reaches x p (fun e => a (congrArg γ e))
    have gp : g r = γ p := congrArg γ eq
    rcases lt_trichotomy r t with l|e|k
    · have lt : r ∈ Ioo 0 t := ⟨hr.1,l⟩
      have m : γ p ∈ L := ⟨r,Ioo_subset_Icc_self lt,gp⟩
      have n : γ p ∉ closure R := by rw [cr.isClosed.closure_eq,← gp]; exact offl _ lt
      left
      refine ⟨⟨r,lt,gp⟩,sub_neg.mpr ?_⟩
      rw [Metric.infDist_zero_of_mem m]
      exact (Metric.infDist_pos_iff_notMem_closure nr.nonempty).mp n
    · exact (b (gp.symm.trans ((congrArg g e).trans gt))).elim
    have rt : r ∈ Ioo t 1 := ⟨k,hr.2⟩
    have m : γ p ∈ R := ⟨r,Ioo_subset_Icc_self rt,gp⟩
    have n : γ p ∉ closure L := by rw [cl.isClosed.closure_eq,← gp]; exact offr _ rt
    right
    refine ⟨⟨r,rt,gp⟩,sub_pos.mpr ?_⟩
    rw [Metric.infDist_zero_of_mem m]
    exact (Metric.infDist_pos_iff_notMem_closure nl.nonempty).mp n
  refine ⟨f,cf,?_,?_⟩
  · intro P h e
    by_contra! n
    rcases sign P h n.1 n.2 with a|a
    · exact a.2.ne e
    exact a.2.ne' e
  intro V v vx vz Y y yx yz
  rcases sign V v vx vz with ⟨v0,lv⟩|⟨v1,rv⟩ <;>
    rcases sign Y y yx yz with ⟨y0,ly⟩|⟨y1,ry⟩
  · exact .inr (make_apart cg sub sr cr nr xr zr offl v0 y0)
  · exact .inl (mul_neg_of_neg_of_pos lv ry)
  · exact .inl (mul_neg_of_pos_of_neg rv ly)
  exact .inr (make_apart cg sub sl cl nl xl zl offr v1 y1)

end SquarePeg.ArcReturn
