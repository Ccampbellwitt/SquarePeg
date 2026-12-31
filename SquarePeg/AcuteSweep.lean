import SquarePeg.ProbeSeed
import SquarePeg.AcutePin
import SquarePeg.ClopenSupport

/-! Earlier centers on the quarter circle through a selected acute contact.
The projection theorem takes a clopen degree on the actual sweep as input. -/
noncomputable section
namespace SquarePeg.AcuteSweep
open Set AcutePin CenterRays LocalDegree
open Complex (I)

variable {B H A W : ℂ} {t : ℝ} {R r a b d l : ℝ}

theorem along (h : A = strip B H t) (ht : t ∈ Icc (0:ℝ) 1) :
    k * ‖A-H‖ = (1-t)*‖B-H‖ ∧ ‖dia B A-H‖ = t*‖B-H‖ := by
  subst A
  constructor
  · have e : k * ‖midpoint B H-H‖ = ‖B-H‖ := by
      have q : (k * ‖midpoint B H-H‖)^2 = ‖B-H‖^2 := by
        rw [mul_pow,kk,middle_bound]
      nlinarith [mul_nonneg k_pos.le (norm_nonneg (midpoint B H-H)), norm_nonneg (B-H)]
    rw [strip_affine, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    linear_combination (1-t)*e
  rw [strip_dia, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]

theorem circle (h : A = strip B H t) :
    ‖dia B A-B‖^2 = ‖B-H‖^2 + ‖dia B A-H‖^2 := by
  subst A
  have e : H + I*t*(B-H)-B = (I*t-1)*(B-H) := by ring
  have s : ‖I*t-1‖^2 = 1 + t^2 := by
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  rw [strip_dia, e, norm_mul, mul_pow, s, add_sub_cancel_left, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem sizes (h : A = strip B H t) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖B-H‖ = k*‖A-H‖ + ‖dia B A-H‖ ∧
    2*‖A-B‖^2 = ‖B-H‖^2 + ‖dia B A-H‖^2 := by
  have ⟨a',d'⟩ := along h ht
  exact ⟨by linarith, (side_ratio (B := B) (X := A)).symm.trans (circle h)⟩

theorem exact_length (e : b = k*a + d) (f : 2*l^2 = b^2+d^2) :
    l^2 = a^2 + k*a*d + d^2 := by
  rw [e] at f
  linear_combination f/2 + a^2/2*kk

theorem above (e : b = k*a + d) (f : 2*l^2 = b^2+d^2)
    (ha : 0 ≤ a) (hd : 0 < d) (hl : 0 ≤ l) :
    a < l ∧ b ≤ k*l := by
  constructor
  · nlinarith [exact_length e f, mul_nonneg (mul_nonneg k_pos.le ha) hd.le]
  have sq : (k*l)^2 = 2*l^2 := by rw [mul_pow,kk]
  nlinarith [mul_nonneg k_pos.le hl]

theorem lower (e : b = k*a + d) (f : 2*l^2 = b^2+d^2)
    (ar : R ≤ a) (dr : R ≤ d) (pos : 0 ≤ R) :
    (1+k)*R ≤ b ∧ (2+k)*R^2 ≤ l^2 := by
  have h : (1+k)*R ≤ b := by linarith [mul_le_mul_of_nonneg_left ar k_pos.le]
  refine ⟨h,?_⟩
  have sq : ((1+k)*R)^2 = (3+2*k)*R^2 := by linear_combination R^2*kk
  have bound := pow_le_pow_left₀ (mul_nonneg (add_nonneg zero_le_one k_pos.le) pos) h 2
  rw [sq] at bound
  linarith [pow_le_pow_left₀ pos dr 2]

/-- An off-curve prediction on the exterior side is already
at least as far from an interior center as its nearest contact. -/
theorem across (ρ : ℂ → ℝ)
    (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (h : A = strip B H t) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : ρ A ≤ 0) (hd : ρ (dia B A) ≤ 0) (rH : 0 ≤ ρ H)
    (recW : r ≤ ρ H) (pin : ‖B-W‖ = r) :
    (1+k)*ρ H ≤ ‖B-H‖ ∧ (2+k)*(ρ H)^2 ≤ ‖A-B‖^2 ∧
    (1+k)*ρ H-r ≤ ‖H-W‖ ∧ (2+k)*r^2 ≤ ‖A-B‖^2 := by
  have ⟨e,f⟩ := sizes h ht
  have ⟨m,n⟩ := lower e f (by linarith [lip H A]) (by linarith [lip H (dia B A)]) rH
  have nr : 0 ≤ r := pin ▸ norm_nonneg _
  exact ⟨m,n,by linarith [norm_sub_le_norm_sub_add_norm_sub B W H, norm_sub_rev W H],
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nr recW 2)
      (add_nonneg (by norm_num) k_pos.le)).trans n⟩

theorem before (ρ : ℂ → ℝ)
    (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (h : A = strip B H t) (ht : t ∈ Ioo (0:ℝ) 1)
    (ha : ρ A = 0) (pos : 0 < ρ H) (recW : r ≤ ρ H) :
    r < ‖A-B‖ ∧ ‖B-H‖ ≤ k*‖A-B‖ := by
  have ⟨e,f⟩ := sizes h (Ioo_subset_Icc_self ht)
  have d : 0 < ‖dia B A-H‖ := by
    rw [(along h (Ioo_subset_Icc_self ht)).2]
    apply mul_pos ht.1
    apply norm_pos_iff.mpr
    apply sub_ne_zero.mpr
    intro eq
    rw [eq] at h
    simp [strip,AcutePin.midpoint] at h
    exact pos.ne' (h ▸ ha)
  have h' := above e f (norm_nonneg _) d (norm_nonneg _)
  exact ⟨lt_of_le_of_lt (by linarith [lip H A]) h'.1,h'.2⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X]
    {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    {F : Type*} [AddZeroClass F]

/-- A clopen degree on the compact space of matched centers. Missing
one prescribed parameter is enough to annihilate the degree. Pick
a negative fiber and a nonnegative fiber. A compact connected part
of the very same matches joins the negative fiber to a zero and is
nonpositive throughout. No continuous choice of center is needed. -/
theorem reach (p : X → Y) (cp : Continuous p) (D : Weight X F)
    (ne : D.val univ ≠ 0)
    (drop : ∀ V, IsClopen V → ∀ y, y ∉ p '' V → D.val V = 0)
    (u : Y → ℝ) (cu : Continuous u) (x y : Y) (lo : u x < 0) (hi : 0 ≤ u y) :
    ∃ S L : Set X, IsCompact S ∧ IsConnected S ∧ p '' S = univ ∧ L ⊆ S ∧
      IsCompact L ∧ IsConnected L ∧ x ∈ p '' L ∧ (∀ z ∈ L, u (p z) ≤ 0) ∧
      ∃ z ∈ L, u (p z) = 0 := by
  obtain ⟨S,k,c,full⟩ := full_projection D.val p cp D.empty ne D.add drop
  obtain ⟨a',ma,rfl⟩ := (show x ∈ p '' S by rw [full]; trivial)
  obtain ⟨b',mb,rfl⟩ := (show y ∈ p '' S by rw [full]; trivial)
  let K := S ∩ {z | 0 ≤ -(u (p z))}
  have ck : IsCompact K := k.inter_right (isClosed_le continuous_const (cu.comp cp).neg)
  have ak : a' ∈ K := ⟨ma,neg_nonneg.mpr lo.le⟩
  have rch := ProbePolygon.clip (cu.comp cp).neg ck (fun z hz => hz.2)
    c.isPreconnected (fun z h m => ⟨h,m⟩) ma ak mb (neg_nonpos.mpr hi)
  obtain ⟨z,zL,hz⟩ := rch.2
  haveI := isCompact_iff_compactSpace.mp ck
  let L := connectedComponentIn K a'
  have sl := connectedComponentIn_subset K a'
  refine ⟨S,L,k,c,full,sl.trans inter_subset_left,?_,?_,
    ⟨a',mem_connectedComponentIn ak,rfl⟩,fun w hw => neg_nonneg.mp (sl hw).2,
    z,zL,neg_eq_zero.mp hz⟩
  · rw [show L = _ from connectedComponentIn_eq_image ak]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  rw [show L = _ from connectedComponentIn_eq_image ak]
  exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- At a record the retained connected part is protected
at that scale. Its zero is a true acute triangle on the prescribed
color, using the same center and time as the size inequalities. -/
theorem protected_contact
    (p : X → Y) (cp : Continuous p) (D : Weight X F)
    (ne : D.val univ ≠ 0)
    (drop : ∀ V, IsClopen V → ∀ y, y ∉ p '' V → D.val V = 0)
    (ρ : ℂ → ℝ) (cr : Continuous ρ) (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (pin : ‖B-W‖ = r) (hb : ρ B = 0)
    (γ : Y → ℂ) (cg : Continuous γ) (onCurve : ∀ v, ρ (γ v) = 0)
    (σ : ℝ) (color : ∀ v, 0 < σ * ρ (adj B (γ v)))
    (x y : Y) (lo : ρ (dia B (γ x)) < 0) (hi : 0 < ρ (dia B (γ y)))
    (O : X → ℂ) (τ : X → ℝ) (matchA : ∀ z, γ (p z) = strip B (O z) (τ z))
    (time : ∀ z, τ z ∈ Ioo (0:ℝ) 1)
    (pos : ∀ z, 0 < ρ (O z)) (record : ∀ z, r ≤ ρ (O z)) :
    ∃ S L : Set X, IsCompact S ∧ IsConnected S ∧ p '' S = univ ∧ L ⊆ S ∧
      IsCompact L ∧ IsConnected L ∧ x ∈ p '' L ∧
      (∀ z ∈ S, r < ‖γ (p z)-B‖ ∧ ‖B-O z‖ ≤ k*‖γ (p z)-B‖) ∧
      (∀ z ∈ L, ρ (dia B (γ (p z))) ≤ 0 ∧
        (1+k)*ρ (O z) ≤ ‖B-O z‖ ∧ (1+k)*ρ (O z)-r ≤ ‖O z-W‖ ∧
        (2+k)*r^2 ≤ ‖γ (p z)-B‖^2) ∧
      ∃ z ∈ L, ρ B = 0 ∧ ρ (γ (p z)) = 0 ∧ ρ (dia B (γ (p z))) = 0 ∧
        0 < σ * ρ (adj B (γ (p z))) := by
  obtain ⟨S,L,kS,cS,full,sl,kL,cL,xL,neg,z,zL,hz⟩ :=
    reach p cp D ne drop (fun v => ρ (dia B (γ v))) (by unfold dia; fun_prop) x y lo hi.le
  refine ⟨S,L,kS,cS,full,sl,kL,cL,xL,fun w _ =>
    before _ lip (matchA w) (time w) (onCurve _) (pos _) (record _),?_,
    z,zL,hb,onCurve _,hz,color _⟩
  intro w hw
  obtain ⟨m,_,h,n⟩ := across _ lip (matchA w) (Ioo_subset_Icc_self (time w))
    (onCurve _).le (neg w hw) (pos w).le (record w) pin
  exact ⟨neg w hw,m,h,n⟩

end SquarePeg.AcuteSweep
end
