import SquarePeg.ProtectedMidpoint
import SquarePeg.StripCrossing

/-!
# Symmetric kites from a supporting line of a Jordan curve

Put the fixed extreme vertex at the origin and the curve in
the closed right half-plane. The support face may have ties.
The other three marks are C, M, B in order along the cut curve.

Only the distance of C from the origin is bounded below in the
definition. Closed weak inequalities suffice to obtain uniform
protection of the full kite, including the angle of its axis.
-/

noncomputable section
namespace SquarePeg.SupportKite
open Set Exchange
open scoped unitInterval

/-- A parametrization cut at zero. The real part is the depth from
the supporting line. The last condition allows either end of its face. -/
structure Supported (γ : I → ℂ) : Prop where
  cont : Continuous γ
  left : γ 0 = 0
  right : γ 1 = 0
  simple : ∀ s t, γ s = γ t → γ s ≠ 0 → s = t
  depth : ∀ t, 0 ≤ (γ t).re
  extreme : ∀ s t, γ s + γ t = 0 → γ s = 0

abbrev Marks := I × I × I × Circle
variable {γ : I → ℂ} {δ : ℝ} {p : Marks}

def C (γ : I → ℂ) (p : Marks) := γ p.1
def M (γ : I → ℂ) (p : Marks) := γ p.2.1
def B (γ : I → ℂ) (p : Marks) := γ p.2.2.1
def axis (p : Marks) : ℂ := p.2.2.2
def h (γ : I → ℂ) (p : Marks) := ‖C γ p + B γ p‖ / 2
def a (γ : I → ℂ) (p : Marks) := ‖B γ p - C γ p‖ / 2
def b (γ : I → ℂ) (p : Marks) := ‖M γ p‖ / 2

theorem axis_ne (p) : axis p ≠ 0 := p.2.2.2.coe_ne_zero
theorem axis_cont : Continuous axis := by unfold axis; fun_prop
theorem Supported.cc (g : Supported γ) : Continuous (C γ) := g.cont.comp continuous_fst
theorem Supported.cm (g : Supported γ) : Continuous (M γ) :=
  g.cont.comp (continuous_fst.comp continuous_snd)
theorem Supported.cb (g : Supported γ) : Continuous (B γ) :=
  g.cont.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
theorem Supported.ch (g : Supported γ) : Continuous (h γ) :=
  (g.cc.add g.cb).norm.div_const _
theorem Supported.ca (g : Supported γ) : Continuous (a γ) :=
  (g.cb.sub g.cc).norm.div_const _
theorem Supported.cl (g : Supported γ) : Continuous (b γ) :=
  g.cm.norm.div_const _

/-- The order, actual positions and a lower bound on the chosen side.
The parameter set allows all endpoint coincidences a priori. -/
def Kites (γ : I → ℂ) (δ : ℝ) : Set Marks :=
  {p | p.1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2.1 ∧ δ ≤ ‖C γ p‖ ∧ h γ p ≤ b γ p ∧
    C γ p = (h γ p - a γ p * Complex.I) * axis p ∧
    M γ p = (2 * b γ p) * axis p ∧
    B γ p = (h γ p + a γ p * Complex.I) * axis p}

theorem Supported.compact (g : Supported γ) (δ : ℝ) : IsCompact (Kites γ δ) := by
  have ce := axis_cont
  have ch := Complex.continuous_ofReal.comp g.ch
  have ca := Complex.continuous_ofReal.comp g.ca
  have cl := Complex.continuous_ofReal.comp g.cl
  exact IsClosed.isCompact <|
    (isClosed_le continuous_fst (continuous_fst.comp continuous_snd)).inter <|
    (isClosed_le (continuous_fst.comp continuous_snd)
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).inter <|
    (isClosed_le continuous_const g.cc.norm).inter <|
    (isClosed_le g.ch g.cl).inter <|
    (isClosed_eq g.cc ((ch.sub (ca.mul continuous_const)).mul ce)).inter <|
    (isClosed_eq g.cm ((continuous_const.mul cl).mul ce)).inter <|
    isClosed_eq g.cb ((ch.add (ca.mul continuous_const)).mul ce)

/-- A genuine transverse chord, positive separation from the fixed
apex to its midpoint, and a strictly inward axis. -/
theorem Supported.strict (g : Supported γ) (hd : 0 < δ) (k : p ∈ Kites γ δ) :
    0 < a γ p ∧ 0 < h γ p ∧ 0 < (axis p).re := by
  obtain ⟨l,r,side,le,c,m,d⟩ := k
  have cn : C γ p ≠ 0 := norm_pos_iff.mp (hd.trans_le side)
  have hp : 0 < h γ p := by
    exact half_pos (norm_pos_iff.mpr (fun e => cn (g.extreme _ _ e)))
  have ap : 0 < a γ p := by
    by_contra! ha
    have bc : B γ p = C γ p :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by unfold a at ha; linarith))
    have eq : p.1 = p.2.2.1 := g.simple _ _ bc.symm cn
    have cm : C γ p = M γ p := congrArg γ (le_antisymm l (r.trans_eq eq.symm))
    have bad : h γ p = 2 * b γ p := by
      unfold h b
      rw [bc,← two_mul,norm_mul,cm]
      norm_num
      ring
    linarith
  have re : 0 < (axis p).re := by
    have dc : 0 ≤ (C γ p).re := g.depth _
    have db : 0 ≤ (B γ p).re := g.depth _
    rw [c] at dc
    rw [d] at db
    simp [Complex.mul_re,Complex.sub_re,Complex.add_re] at dc db
    have pos : 0 < h γ p * (axis p).re := by
      by_contra! nh
      have hz : h γ p * (axis p).re = 0 := by linarith
      have iz : a γ p * (axis p).im = 0 := by linarith
      exact axis_ne p (Complex.ext ((mul_eq_zero.mp hz).resolve_left hp.ne')
        ((mul_eq_zero.mp iz).resolve_left ap.ne'))
    exact pos_of_mul_pos_right pos hp.le
  exact ⟨ap,hp,re⟩

/-- A centered kite with equal diagonals gives the unmodified square. -/
theorem Supported.square (g : Supported γ) (hd : 0 < δ) (k : p ∈ Kites γ δ)
    (mid : h γ p = b γ p) (length : a γ p = b γ p) :
    HasCenteredSquare (range γ) := by
  have bp := (g.strict hd k).2.1.trans_eq mid
  obtain ⟨_,_,_,_,c,m,d⟩ := k
  apply square_of_centered_diagonals (G := range γ) (Q := 0) (M := M γ p) (C := C γ p) (B := B γ p)
    ⟨0,g.left⟩ ⟨_,rfl⟩ ⟨_,rfl⟩ ⟨_,rfl⟩
  · rw [sub_zero,m]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr bp.ne')) (axis_ne p)
  · rw [c,m,d,mid,length]
    ring
  · rw [c,m,d,mid]
    ring

/-- All ordered kites of a fixed positive base scale on a square-free
curve share a margin. In particular the two defects cannot tend to zero
together, including at a limit of support contacts with multiple ties. -/
theorem Supported.margin (g : Supported γ) (hd : 0 < δ)
    (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ Kites γ δ, η ≤ a γ p ∧ η ≤ h γ p ∧
      η ≤ (axis p).re ∧ η ≤ b γ p - h γ p + |b γ p - a γ p| := by
  let f (p : Marks) := min (min (a γ p) (h γ p))
    (min (axis p).re (b γ p - h γ p + |b γ p - a γ p|))
  have cf : Continuous f := (g.ca.min g.ch).min ((Complex.continuous_re.comp axis_cont).min
    ((g.cl.sub g.ch).add (g.cl.sub g.ca).abs))
  by_cases non : (Kites γ δ).Nonempty
  · obtain ⟨q,hq,least⟩ := (g.compact δ).exists_isMinOn non cf.continuousOn
    obtain ⟨ap,hp,rp⟩ := g.strict hd hq
    have pos : 0 < b γ q - h γ q + |b γ q - a γ q| := by
      by_contra! bad
      have mx := hq.2.2.2.1
      have eq : h γ q = b γ q := by linarith [abs_nonneg (b γ q - a γ q)]
      have ab := abs_le.mp (show |b γ q - a γ q| ≤ 0 by linarith)
      exact miss (g.square hd hq eq (by linarith [ab.1,ab.2]))
    refine ⟨f q,lt_min (lt_min ap hp) (lt_min rp pos),fun p k => ?_⟩
    have le : f q ≤ f p := least k
    simp only [f,le_min_iff] at le ⊢
    exact ⟨le.1.1,le.1.2,le.2⟩
  · exact ⟨1,one_pos,fun p k => (non ⟨p,k⟩).elim⟩

/-- The ordered completions of the actual chord CB, from the supported
apex side to the opposite side. -/
def nearPoint (γ : I → ℂ) (p : Marks) := ((h γ p - a γ p : ℝ) : ℂ) * axis p
def farPoint (γ : I → ℂ) (p : Marks) := ((h γ p + a γ p : ℝ) : ℂ) * axis p

theorem completions (k : p ∈ Kites γ δ) :
    B γ p - C γ p = Complex.I * (farPoint γ p - nearPoint γ p) ∧
    B γ p + C γ p = farPoint γ p + nearPoint γ p := by
  obtain ⟨_,_,_,_,c,_,d⟩ := k
  unfold farPoint nearPoint
  rw [c,d,Complex.ofReal_add,Complex.ofReal_sub]
  constructor <;> ring

/-- Between the two right-angle tests, one corner lies beyond the
supporting line or equals the fixed apex. The other is no farther
than M. Their two errors add up to a strictly positive depth gap. -/
theorem Supported.depth_gap (g : Supported γ) (hd : 0 < δ)
    (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Kites γ δ, |b γ p - a γ p| ≤ b γ p - h γ p →
      (nearPoint γ p).re ≤ 0 ∧ (farPoint γ p).re ≤ (M γ p).re ∧
      ε ≤ -(nearPoint γ p).re + ((M γ p).re - (farPoint γ p).re) := by
  obtain ⟨η,pos,margin⟩ := g.margin hd miss
  refine ⟨η * η,mul_pos pos pos,fun p k ht => ?_⟩
  obtain ⟨_,_,rp,defect⟩ := margin p k
  have gap : η ≤ 2 * (b γ p - h γ p) := by linarith
  obtain ⟨lo,hi⟩ := abs_le.mp ht
  have dr := mul_le_mul gap rp pos.le (pos.le.trans gap)
  unfold nearPoint farPoint
  rw [k.2.2.2.2.2.1]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_ofNat,Complex.im_ofNat,Complex.mul_im,mul_zero,add_zero]
  refine ⟨mul_nonpos_of_nonpos_of_nonneg (by linarith) (pos.le.trans rp),?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (pos.le.trans rp)
  · linarith

/-- Both transverse contacts have a uniform positive depth deficit
relative to M, throughout the closed sector between the right angles.
In particular they cannot change pockets through an opposite support. -/
theorem Supported.penetration (g : Supported γ) (hd : 0 < δ)
    (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Kites γ δ, |b γ p - a γ p| ≤ b γ p - h γ p →
      max (C γ p).re (B γ p).re + ε ≤ (M γ p).re := by
  obtain ⟨ε,pos,gap⟩ := g.depth_gap hd miss
  refine ⟨ε,pos,fun p k ht => ?_⟩
  have dep : (B γ p).re + (C γ p).re =
      (farPoint γ p).re + (nearPoint γ p).re := by
    simpa only [Complex.add_re] using congrArg Complex.re (completions k).2
  have dc : 0 ≤ (C γ p).re := g.depth _
  have db : 0 ≤ (B γ p).re := g.depth _
  have lim := (gap p k ht).2.2
  rw [← max_add_add_right]
  exact max_le (by linarith) (by linarith)

/-- At one endpoint Q=0 is the third corner of a genuine right
triangle. At the other endpoint M is that corner and the opposite
completion has negative depth. The two parameter values may differ. -/
theorem Supported.boundaries (g : Supported γ) (hd : 0 < δ)
    (miss : ¬ HasCenteredSquare (range γ)) (k : p ∈ Kites γ δ) :
    (b γ p - a γ p = b γ p - h γ p →
      nearPoint γ p = 0 ∧ B γ p = Complex.I * C γ p ∧
        (farPoint γ p).re < (M γ p).re) ∧
    (b γ p - a γ p = -(b γ p - h γ p) →
      farPoint γ p = M γ p ∧ B γ p - M γ p = -Complex.I * (C γ p - M γ p) ∧
        (nearPoint γ p).re < 0) := by
  obtain ⟨ε,pos,gap⟩ := g.depth_gap hd miss
  obtain ⟨per,cent⟩ := completions k
  have nn := sub_nonneg.mpr k.2.2.2.1
  constructor
  · intro eq
    have near : nearPoint γ p = 0 := by
      unfold nearPoint
      rw [show h γ p - a γ p = 0 by linarith]
      simp
    have lim := (gap p k (by rw [eq,abs_of_nonneg nn])).2.2
    rw [near,Complex.zero_re] at lim
    refine ⟨near,?_,by linarith⟩
    rw [near,sub_zero] at per
    rw [near,add_zero] at cent
    rw [← cent] at per
    linear_combination (1 + Complex.I) / 2 * per + (B γ p + C γ p) / 2 * Complex.I_sq
  · intro eq
    have far : farPoint γ p = M γ p := by
      unfold farPoint
      rw [k.2.2.2.2.2.1,show h γ p + a γ p = 2 * b γ p by linarith]
      push_cast
      rfl
    have lim := (gap p k (by rw [eq,abs_neg,abs_of_nonneg nn])).2.2
    rw [far] at lim
    refine ⟨far,?_,by linarith⟩
    rw [far] at per cent
    rw [show nearPoint γ p = B γ p + C γ p - M γ p by
      linear_combination -cent] at per
    linear_combination (1 - Complex.I) / 2 * per + ((B γ p + C γ p) / 2 - M γ p) * Complex.I_sq

end SquarePeg.SupportKite
