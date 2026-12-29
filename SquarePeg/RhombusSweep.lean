import SquarePeg.InwardPassage

/-! # A continuous range of centered rhombi on a curve with two separated arcs

The degree and connected continuation arguments in docs/rhombus-sweep.md
are paper arguments. The exact geometry is verified below.
-/

noncomputable section
namespace SquarePeg.RhombusSweep
open Set

theorem coordinates {X Y Z W : ℂ} {t e : ℝ}
    (center : X+Z-Y-W=Complex.I*↑e) (turn : W-Y=Complex.I*↑t*(Z-X)) :
    X.re-Y.re=W.re-Z.re ∧
    (X.im-W.im)-(Y.im-Z.im)=e ∧
    W.re-Y.re=t*(X.im-Z.im) ∧ Y.im-W.im=t*(X.re-Z.re) := by
  have h := congrArg Complex.re center
  have k := congrArg Complex.im center
  have u := congrArg Complex.re turn
  have v := congrArg Complex.im turn
  simp at h k u v
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem cross_heights (X Y Z W : ℝ) :
    let q := ((X-W)+(Y-Z))/2
    let h := (X+W-Y-Z)/2
    q+h=X-Z ∧ q-h=Y-W := by
  dsimp
  constructor <;> ring

theorem horizontal_gaps {x y z w : ℝ} (hc : x-y=w-z) :
    let r := x-y
    let p := w-x
    r+p=w-y ∧ r-p=x-z ∧ z-y=p := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem vertical_band {X Y Z W M : ℝ} (a : X ∈ Icc 0 M)
    (b : Y ∈ Icc 0 M) (c : Z ∈ Icc 0 M) (d : W ∈ Icc 0 M) :
    |((X-W)+(Y-Z))/2| + |(X+W-Y-Z)/2| ≤ M := by
  rcases le_total 0 (((X-W)+(Y-Z))/2) with h|h <;>
    rcases le_total 0 ((X+W-Y-Z)/2) with k|k <;>
    simp only [abs_of_nonneg, abs_of_nonpos,h,k] <;>
    linarith [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]

theorem one_pair {R L m e : ℝ} (he : 0≤e) (gap : R-L=e)
    (a : m≤R ∨ m≤L) :
    m-e≤R ∧ m-e≤L ∧ m-e/2≤(R+L)/2 := by
  rcases a with a|a <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem homotopy_gap {a m M u : ℝ} (ha : m≤a) (hm : m≤M)
    (hu : u ∈ Icc 0 1) : m≤(1-u)*a+u*M := by
  nlinarith [hu.1,hu.2]

theorem ratio_bounds {t T : ℝ} (ht : 0<t) (lo : 1≤T*t) (hi : t≤T) :
    t⁻¹≤T ∧ 2≤t+t⁻¹ ∧ |t-t⁻¹|≤2*(T-1) := by
  have h : t⁻¹≤T := (inv_le_iff_one_le_mul₀ ht).mpr (by nlinarith)
  have h' : 2≤t+t⁻¹ := by
    apply le_of_mul_le_mul_left _ ht
    nlinarith [mul_inv_cancel₀ ht.ne',sq_nonneg (t-1)]
  exact ⟨h,h',abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem transverse {r p q h t : ℝ} (ht : 0<t)
    (a : r+p=t*(q+h)) (b : q-h=t*(r-p)) :
    2*r=(t+t⁻¹)*q+(t-t⁻¹)*h ∧
    2*p=(t-t⁻¹)*q+(t+t⁻¹)*h := by
  have u : t⁻¹*(q-h)=r-p := by rw [b,inv_mul_cancel_left₀ ht.ne']
  constructor <;> linarith

theorem span {r p q h t T M : ℝ} (ht : 0<t) (ht' : t≤T) (lo : 1≤T*t)
    (a : r+p=t*(q+h)) (b : q-h=t*(r-p)) (c : |q|+|h|≤M) :
    |r|+|p|≤T*M := by
  have hi := (ratio_bounds ht lo ht').1
  have h₁ : |r+p|≤T*M := by
    rw [a,abs_mul,abs_of_pos ht]
    exact mul_le_mul ht' ((abs_add_le q h).trans c) (abs_nonneg _) (ht.le.trans ht')
  have h₂ : |r-p|≤T*M := by
    have e : r-p=t⁻¹*(q-h) := by rw [b,inv_mul_cancel_left₀ ht.ne']
    rw [e,abs_mul,abs_of_pos (inv_pos.mpr ht)]
    exact mul_le_mul hi ((abs_sub q h).trans c) (abs_nonneg _) (ht.le.trans ht')
  obtain ⟨u,v⟩ := abs_le.mp h₁
  obtain ⟨w,z⟩ := abs_le.mp h₂
  rcases le_total 0 r with hr|hr <;> rcases le_total 0 p with hp|hp <;>
    simp only [abs_of_nonneg,abs_of_nonpos,hr,hp] <;> linarith

theorem width_floor {r p q h t T M m : ℝ} (ht : 0<t) (ht' : t≤T)
    (lo : 1≤T*t) (a : r+p=t*(q+h)) (b : q-h=t*(r-p))
    (c : |q|+|h|≤M) (hm : 0≤m) (hq : m≤q) :
    m-(T-1)*(M-m)≤r := by
  obtain ⟨_,e,f⟩ := ratio_bounds ht lo ht'
  have hf : 0≤T-1 := by linarith [abs_nonneg (t-t⁻¹)]
  have hd : |h|≤M-m := by linarith [le_abs_self q]
  have hmul : |(t-t⁻¹)*h|≤2*(T-1)*(M-m) := by
    rw [abs_mul]
    exact mul_le_mul f hd (abs_nonneg _) (by linarith)
  have hu := (transverse ht a b).1
  nlinarith [(abs_le.mp hmul).1, mul_le_mul_of_nonneg_right e (hm.trans hq)]

theorem shape_equation {r p q h t : ℝ}
    (a : r+p=t*(q+h)) (b : q-h=t*(r-p)) :
    r^2+h^2=p^2+q^2 := by
  have u := congrArg (fun z : ℝ => z*(r-p)) a
  have v := congrArg (fun z : ℝ => z*(q+h)) b
  dsimp at u v
  linarith


theorem flat_sign {r p q h t M e : ℝ} (ht : 0<t)
    (gap : M<t^2*(M-e)) (hq : q=M-e/2) (hh : -(e/2)≤h)
    (a : r+p=t*(q+h)) (b : q-h=t*(r-p)) : 0<p := by
  have c : M<t^2*(q+h) := by
    exact lt_of_lt_of_le gap (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg t))
  have d : t*(r-p)≤M := by linarith
  have f : t*(r+p)=t^2*(q+h) := by rw [a]; ring
  have u := lt_of_mul_lt_mul_left (show t*(r-p)<t*(r+p) by linarith) ht.le
  linarith

theorem flat_model {t M e : ℝ} (ht : 0<t)
    (gap : M<t^2*(M-e)) (he : 0<e) (hm : e<M) :
    let r := (t*M+(M-e)/t)/2
    let p := (t*M-(M-e)/t)/2
    0<p ∧ p<r ∧ r+p=t*M ∧ t*(r-p)=M-e := by
  dsimp
  have h : (M-e)/t<t*M := (div_lt_iff₀ ht).mpr (by nlinarith [sq_nonneg t])
  have k := div_pos (sub_pos.mpr hm) ht
  refine ⟨by linarith,by linarith,by ring,?_⟩
  field_simp
  ring

theorem flat_uniqueness {t M e r p : ℝ} (ht : 0<t)
    (a : r+p=t*M) (b : t*(r-p)=M-e) :
    r=(t*M+(M-e)/t)/2 ∧ p=(t*M-(M-e)/t)/2 := by
  have u : (M-e)/t=r-p := (div_eq_iff ht.ne').mpr (by linarith)
  constructor <;> linarith

theorem diagonal_ratio {X Y Z W : ℂ} {t : ℝ} (ht : 0<t)
    (turn : W-Y=Complex.I*↑t*(Z-X)) :
    ‖W-Y‖=t*‖Z-X‖ := by
  rw [turn,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ht,one_mul]

theorem strict_imbalance {X Y Z W : ℂ} {t : ℝ} (ht : 0<t)
    (turn : W-Y=Complex.I*↑t*(Z-X)) (hn : Z-X≠0) :
    (‖W-Y‖<‖Z-X‖ ↔ t<1) ∧ (‖Z-X‖<‖W-Y‖ ↔ 1<t) := by
  rw [diagonal_ratio ht turn]
  have he := norm_pos_iff.mpr hn
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

theorem rhombus_sides {X Y Z W : ℂ} {t : ℝ}
    (center : W+Y=Z+X) (turn : W-Y=Complex.I*↑t*(Z-X)) :
    ‖X-Y‖=‖W-X‖ ∧ ‖Z-Y‖=‖W-X‖ ∧ ‖W-Z‖=‖W-X‖ := by
  have u := congrArg Complex.re turn
  have v := congrArg Complex.im turn
  have c := congrArg Complex.re center
  have d := congrArg Complex.im center
  simp at u v c d
  have hz : Z-Y=W-X := by linear_combination -center
  have hw : W-Z=X-Y := by linear_combination center
  have h : ‖X-Y‖=‖W-X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    have A : (X.re-Y.re)+(W.re-X.re)=t*((X.im-W.im)+(X.im-Y.im)) := by
      linear_combination u + t*d
    have B : (X.im-W.im)-(X.im-Y.im)=t*((X.re-Y.re)-(W.re-X.re)) := by
      linear_combination -v + t*c
    have L := shape_equation A B
    linarith
  exact ⟨h,by rw [hz],by rw [hw,h]⟩

theorem diagonal_identity {X Y Z W : ℂ} (center : W+Y=Z+X)
    (sides : ‖X-Y‖=‖W-X‖) :
    ‖W-Y‖^2+‖Z-X‖^2=4*‖W-X‖^2 := by
  have h : Z=W+Y-X := by linear_combination -center
  have hs := congrArg (fun u : ℝ => u^2) sides
  dsimp at hs
  rw [h]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im] at hs ⊢
  linarith

theorem positive_diagonals {a b s m T : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hm : 0<m) (hs : m≤s) (ht : 1≤T) (id : a^2+b^2=4*s^2)
    (l : b≤T*a) (u : a≤T*b) :
    2*m^2≤(T*a)^2 ∧ 2*m^2≤(T*b)^2 := by
  have v : a≤T*a := by nlinarith
  have w : b≤T*b := by nlinarith
  have k : m^2≤s^2 := by nlinarith
  exact ⟨by nlinarith [pow_le_pow_left₀ ha v 2,pow_le_pow_left₀ hb l 2],
    by nlinarith [pow_le_pow_left₀ ha u 2,pow_le_pow_left₀ hb w 2]⟩


theorem protected_ratio {X Y Z W : ℂ} {t m T : ℝ} (ht : 0<t) (bnd : t≤T)
    (lo : 1≤T*t) (hT : 1≤T) (hm : 0<m)
    (side : m≤X.im-W.im) (center : W+Y=Z+X)
    (turn : W-Y=Complex.I*↑t*(Z-X)) :
    m≤‖W-X‖ ∧ 2*m^2≤(T*‖W-Y‖)^2 ∧ 2*m^2≤(T*‖Z-X‖)^2 := by
  have h := Complex.abs_im_le_norm (W-X)
  rw [Complex.sub_im] at h
  have hs : m≤‖W-X‖ := by linarith [neg_le_abs (W.im-X.im)]
  refine ⟨hs,positive_diagonals (norm_nonneg _) (norm_nonneg _) hm hs hT
    (diagonal_identity center (rhombus_sides center turn).1) ?_ ?_⟩
  · rw [diagonal_ratio ht turn,← mul_assoc]
    simpa using mul_le_mul_of_nonneg_right lo (norm_nonneg (Z-X))
  · rw [diagonal_ratio ht turn]
    exact mul_le_mul_of_nonneg_right bnd (norm_nonneg _)

theorem square_length {X Y Z W : ℂ} {m M : ℝ}
    (hm : 0<m) (side : m≤X.im-W.im) (center : W+Y=Z+X)
    (turn : W-Y=Complex.I*(Z-X)) (a : X.im-Z.im≤M) (b : Y.im-W.im≤M) :
    ‖W-X‖ ∈ Icc m M := by
  have h := Complex.abs_im_le_norm (W-X)
  rw [Complex.sub_im] at h
  obtain ⟨u,v,e⟩ := InwardPassage.center_coordinates turn center
  have ht : |W.re-X.re|+(X.im-W.im)≤M := by
    rw [← le_sub_iff_add_le]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hu := sq_abs (W.re-X.re)
  have hd : 0≤X.im-W.im := by linarith
  have hf := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) hd) ht 2
  exact ⟨by linarith [neg_le_abs (W.im-X.im)], by
    nlinarith [mul_nonneg (abs_nonneg (W.re-X.re)) hd,abs_nonneg (W.re-X.re)]⟩

theorem square_at_ratio_one {G : Set ℂ} {X Y Z W : ℂ} {m M : ℝ}
    (hx : X∈G) (hy : Y∈G) (hz : Z∈G) (hw : W∈G)
    (hm : 0<m) (side : m≤X.im-W.im) (center : W+Y=Z+X)
    (turn : W-Y=Complex.I*(Z-X)) (a : X.im-Z.im≤M) (b : Y.im-W.im≤M) :
    Exchange.HasCenteredSquare G ∧ ‖W-X‖ ∈ Icc m M := by
  have nz : Z-X≠0 := by
    intro he
    rw [he,mul_zero] at turn
    have u : X=W := by linear_combination -(1/2:ℂ)*turn - (1/2:ℂ)*center - (1/2:ℂ)*he
    rw [u] at side
    linarith
  exact ⟨Exchange.square_of_centered_diagonals hx hy hz hw nz turn center,
    square_length hm side center turn a b⟩

theorem connected_square {K : Type*} [TopologicalSpace K] {S : Set K}
    (conn : IsPreconnected S) {G : Set ℂ} {X Y Z W : K → ℂ}
    {t : K → ℝ} {m M : ℝ} (hm : 0<m)
    (marks : ∀ j ∈ S, X j∈G ∧ Y j∈G ∧ Z j∈G ∧ W j∈G)
    (center : ∀ j ∈ S, W j+Y j=Z j+X j)
    (turn : ∀ j ∈ S, W j-Y j=Complex.I*↑(t j)*(Z j-X j))
    (bounds : ∀ j ∈ S, m≤(X j).im-(W j).im ∧ (X j).im-(Z j).im≤M ∧
      (Y j).im-(W j).im≤M) (c : ContinuousOn t S)
    {l r : K} (hl : l ∈ S) (hr : r ∈ S) (lo : t l<1) (hi : 1<t r) :
    Exchange.HasCenteredSquare G ∧ ∃ j ∈ S, t j=1 ∧
      W j-Y j=Complex.I*(Z j-X j) ∧ ‖W j-X j‖ ∈ Icc m M := by
  obtain ⟨j,hj,he⟩ := conn.intermediate_value hl hr c (show (1:ℝ) ∈ Icc (t l) (t r)
    from ⟨lo.le,hi.le⟩)
  obtain ⟨hx,hy,hz,hw⟩ := marks j hj
  obtain ⟨side,a,b⟩ := bounds j hj
  have h := turn j hj
  rw [he,Complex.ofReal_one,mul_one] at h
  obtain ⟨sq,sz⟩ := square_at_ratio_one hx hy hz hw hm side (center j hj) h a b
  exact ⟨sq,j,hj,he,h,sz⟩

end SquarePeg.RhombusSweep
end
