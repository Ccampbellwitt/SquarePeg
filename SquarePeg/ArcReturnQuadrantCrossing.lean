import SquarePeg.ArcReturnCornerOrder

/-! Disjoint connected sets cannot cross between opposite boundary
contacts in a supporting quadrant. The second corner supplies a strict
linear support, eliminating a need to extend any path beyond the curve. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

def depth (e X T : ℂ) := (e*(T-X)).re + (e*(T-X)).im

def detAt (e X A B : ℂ) :=
  (e*(A-X)).re * (e*(B-X)).im - (e*(A-X)).im * (e*(B-X)).re

theorem depth_cont (e X : ℂ) : Continuous (depth e X) := by
  have c : Continuous fun T : ℂ => e*(T-X) := continuous_const.mul (continuous_id.sub continuous_const)
  exact (Complex.continuous_re.comp c).add (Complex.continuous_im.comp c)

theorem depth_strict {e X T : ℂ} (ne : e ≠ 0) (nt : T ≠ X)
    (p : 0 ≤ (e*(T-X)).re ∧ 0 ≤ (e*(T-X)).im) : 0 < depth e X T := by
  unfold depth
  by_contra! h
  apply mul_ne_zero ne (sub_ne_zero.mpr nt)
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith [p.1,p.2]

theorem height_inj {e f X Z A B : ℂ} (ne : e ≠ 0) (s : 0 < depth f Z X)
    (b : 0 < depth e X B)
    (h : depth e X A * depth f Z B - depth f Z A * depth e X B = 0)
    (d : detAt e X A B = 0) : A = B := by
  have base : (depth e X B:ℂ)*(A-X) = (depth e X A:ℂ)*(B-X) := by
    apply mul_left_cancel₀ ne
    rw [mul_left_comm e, mul_left_comm e (↑(depth e X A))]
    apply Complex.ext
    · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      unfold depth detAt at *
      simp only [Complex.mul_re,Complex.mul_im] at d ⊢
      linarith only [d]
    · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
      unfold depth detAt at *
      simp only [Complex.mul_re,Complex.mul_im] at d ⊢
      linarith only [d]
  have l : depth e X B * (depth f Z A - depth f Z X) =
      depth e X A * (depth f Z B - depth f Z X) := by
    have w := congrArg (fun z : ℂ => (f*z).re + (f*z).im) base
    dsimp only at w
    rw [mul_left_comm f,mul_left_comm f (↑(depth e X A))] at w
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,add_zero] at w
    unfold depth at w ⊢
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] at w ⊢
    linarith only [w]
  have eq : depth e X A = depth e X B := by
    apply mul_right_cancel₀ s.ne'
    linarith only [h,l]
  rw [eq] at base
  exact sub_left_inj.mp (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr b.ne') base)

theorem quadrant_crossing {A B : Set ℂ} {X Z V Y e f : ℂ}
    (ca : IsCompact A) (na : IsConnected A) (cb : IsCompact B) (nb : IsConnected B)
    (x : X ∈ A) (z : Z ∈ A) (v : V ∈ B) (y : Y ∈ B) (ne : e ≠ 0)
    (s : 0 < depth f Z X) (t : 0 < depth e X Z)
    (b : ∀ P ∈ B, 0 < depth e X P ∧ 0 < depth f Z P)
    (a : ∀ P ∈ A, 0 ≤ (e*(P-X)).re ∧ 0 ≤ (e*(P-X)).im)
    (vx : (e*(V-X)).im = 0) (vy : 0 ≤ (e*(V-X)).re)
    (yx : (e*(Y-X)).re = 0) (yy : 0 ≤ (e*(Y-X)).im) :
    ∃ P ∈ A, P ∈ B := by
  haveI : CompactSpace A := isCompact_iff_compactSpace.mp ca
  haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp na
  haveI : CompactSpace B := isCompact_iff_compactSpace.mp cb
  haveI : ConnectedSpace B := isConnected_iff_connectedSpace.mp nb
  let G := fun p : B × A =>
    depth e X p.2.val * depth f Z p.1.val - depth f Z p.2.val * depth e X p.1.val
  have cu : Continuous fun p : B × A => p.1.val := continuous_subtype_val.comp continuous_fst
  have cw : Continuous fun p : B × A => p.2.val := continuous_subtype_val.comp continuous_snd
  have cg : Continuous G :=
    (((depth_cont _ _).comp cw).mul ((depth_cont _ _).comp cu)).sub
      (((depth_cont _ _).comp cw).mul ((depth_cont _ _).comp cu))
  have dx : depth e X X = 0 := by simp [depth]
  have dz : depth f Z Z = 0 := by simp [depth]
  have lo (u : B) : G (u,⟨X,x⟩) < 0 := by
    simp only [G,dx,zero_mul,zero_sub,neg_lt_zero]
    exact mul_pos s (b _ u.property).1
  have hi (u : B) : 0 < G (u,⟨Z,z⟩) := by
    simp only [G,dz,zero_mul,sub_zero]
    exact mul_pos t (b _ u.property).2
  obtain ⟨K,_,n,hit,onto⟩ := Exchange.continuum_projection G cg ⟨X,x⟩ ⟨Z,z⟩ lo hi
  obtain ⟨r,hr⟩ := onto ⟨V,v⟩
  obtain ⟨w,hw⟩ := onto ⟨Y,y⟩
  let F := fun p : B × A => detAt e X p.2.val p.1.val
  have c1 : Continuous fun p : B × A => e*(p.1.val-X) :=
    continuous_const.mul (cu.sub continuous_const)
  have c2 : Continuous fun p : B × A => e*(p.2.val-X) :=
    continuous_const.mul (cw.sub continuous_const)
  have cf : Continuous F :=
    ((Complex.continuous_re.comp c2).mul (Complex.continuous_im.comp c1)).sub
      ((Complex.continuous_im.comp c2).mul (Complex.continuous_re.comp c1))
  have l : F (⟨V,v⟩,r) ≤ 0 := by
    simp only [F,detAt,vx,mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg (a _ r.property).2 vy
  have h : 0 ≤ F (⟨Y,y⟩,w) := by
    simp only [F,detAt,yx,mul_zero,sub_zero]
    exact mul_nonneg (a _ w.property).1 yy
  obtain ⟨p,hp,q⟩ := n.isPreconnected.intermediate_value hr hw cf.continuousOn
    (show (0:ℝ) ∈ Icc (F (⟨V,v⟩,r)) (F (⟨Y,y⟩,w)) from ⟨l,h⟩)
  have eq : p.2.val = p.1.val := height_inj ne s (b _ p.1.property).1 (hit _ hp) q
  exact ⟨_,p.2.property,eq.symm ▸ p.1.property⟩

end SquarePeg.ArcReturn
