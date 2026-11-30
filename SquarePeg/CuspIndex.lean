import Mathlib
namespace SquarePeg

theorem cusp_index_ray_contact (p q a L : ℝ)
    (h : L = (p-q)*a-p*q*L) :
    (1+p*q)*L=(p-q)*a := by
  nlinarith

theorem cusp_index_ray_positive (p q a : ℝ)
    (hp : q < p) (ha : 0 < a) (hd : 0 < 1+p*q) :
    0 < (p-q)^2*a/(1+p*q) := by
  exact div_pos (mul_pos (pow_pos (sub_pos.mpr hp) 2) ha) hd

theorem cusp_index_defect_bound (H K D e L : ℝ)
    (h : D=H-K) (hk : K ≤ 2*e^2*L)
    (hh : 2*e^2*L < H) : 0 < D := by linarith

theorem cusp_index_contact_lower (H L e : ℝ)
    (h : H-L ≤ e^2*L) : H ≤ (1+e^2)*L := by nlinarith

theorem cusp_index_contact_upper (H L e : ℝ)
    (h : L-H ≤ e^2*L) : (1-e^2)*L ≤ H := by nlinarith

theorem cusp_index_arm_balance (x y : ℝ)
    (h : x+y=1) (he : x=y) : x=1/2 ∧ y=1/2 := by
  constructor <;> linarith

theorem cusp_index_middle_length (L x y z : ℝ)
    (h : L=x+y+z) (hx : x ≤ 2) (hz : z ≤ 2) :
    L-4 ≤ y := by linarith

theorem cusp_index_cutoff_stability (D Dn k err : ℝ)
    (h : D=k) (he : |Dn-D| ≤ err) (hk : err < k) :
    0 < Dn := by
  have hh := (abs_le.mp he).1
  linarith

theorem cusp_index_outer_parity (a b : ZMod 2)
    (h : a+b=1) (hb : b=0) : a=1 := by
  simpa [hb] using h

end SquarePeg


namespace SquarePeg

/-- Strictly positive continuous functions on compact intervals have a
strictly positive uniform lower bound. -/
theorem compact_interval_positive_margin (m : ℝ → ℝ) (A B : ℝ)
    (hAB : A ≤ B) (hm : Continuous m)
    (hp : ∀ a ∈ Set.Icc A B, 0 < m a) :
    ∃ d : ℝ, 0 < d ∧ ∀ a ∈ Set.Icc A B, d ≤ m a := by
  obtain ⟨a,ha,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Set.Icc A B).Nonempty from ⟨A,le_rfl,hAB⟩)
    hm.continuousOn
  exact ⟨m a,hp a ha,fun x hx => hmin hx⟩

def cuspTubeMargin (f L : ℝ → ℝ) (R a : ℝ) : ℝ :=
  let b := a+f (a+L a)-f a
  let c := a+L a+f (a+L a)-f a
  min (L a) (min (R-(a+L a)) (min b (min (R-b) (min c (R-c)))))

theorem cusp_tube_margin_continuous (f L : ℝ → ℝ) (R : ℝ)
    (hf : Continuous f) (hL : Continuous L) :
    Continuous (cuspTubeMargin f L R) := by
  unfold cuspTubeMargin
  fun_prop

/-- Choose one radius for every point of the compact interval. The six
strict inequalities are the margins used in the pointwise tube lemma. -/
theorem cusp_uniform_tube_radius (f L : ℝ → ℝ) (A B R : ℝ)
    (hAB : A ≤ B) (hf : Continuous f) (hL : Continuous L)
    (hpos : ∀ a ∈ Set.Icc A B, 0 < L a)
    (htop : ∀ a ∈ Set.Icc A B, a+L a < R)
    (hb : ∀ a ∈ Set.Icc A B, a+f (a+L a)-f a ∈ Set.Ioo 0 R)
    (hc : ∀ a ∈ Set.Icc A B, a+L a+f (a+L a)-f a ∈ Set.Ioo 0 R) :
    ∃ eta : ℝ, 0 < eta ∧ ∀ a ∈ Set.Icc A B,
      4*eta < L a ∧ a+L a < R-3*eta ∧
      (3*eta < a+f (a+L a)-f a ∧
        a+f (a+L a)-f a < R-3*eta) ∧
      (3*eta < a+L a+f (a+L a)-f a ∧
        a+L a+f (a+L a)-f a < R-3*eta) := by
  have hp : ∀ a ∈ Set.Icc A B, 0 < cuspTubeMargin f L R a := by
    intro a ha
    simp only [cuspTubeMargin,lt_min_iff]
    obtain ⟨hbl,hbu⟩ := hb a ha
    obtain ⟨hcl,hcu⟩ := hc a ha
    exact ⟨hpos a ha,sub_pos.mpr (htop a ha),hbl,sub_pos.mpr hbu,
      hcl,sub_pos.mpr hcu⟩
  obtain ⟨d,hd,hmin⟩ := compact_interval_positive_margin
    (cuspTubeMargin f L R) A B hAB
    (cusp_tube_margin_continuous f L R hf hL) hp
  refine ⟨d/5,by linarith,?_⟩
  intro a ha
  have hh := hmin a ha
  simp only [cuspTubeMargin,le_min_iff] at hh
  rcases hh with ⟨h1,h2,h3,h4,h5,h6⟩
  exact ⟨by linarith,by linarith,⟨by linarith,by linarith⟩,
    ⟨by linarith,by linarith⟩⟩

/-- Different branches with a strict gap are disjoint in graph
coordinates, including when their horizontal coordinates differ. -/
theorem cusp_branches_distinct (f g : ℝ → ℝ) (x y R : ℝ)
    (hx : x ∈ Set.Ioo 0 R)
    (hsep : ∀ a ∈ Set.Ioo 0 R, g a < f a) :
    (x,f x) ≠ (y,g y) := by
  intro h
  have hxy : x=y := congrArg Prod.fst h
  subst y
  have hfg : f x=g x := congrArg Prod.snd h
  exact (ne_of_gt (hsep x hx)) hfg

end SquarePeg
