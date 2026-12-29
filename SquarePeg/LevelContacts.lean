import SquarePeg.MovingVertex
import SquarePeg.RayEscape

/-! Restrict to a moving level while retaining both genuine triangle contacts. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

abbrev Box := I × I

def clipped (z : ℂ) (d k : ℝ) : ℂ :=
  ⟨min z.re d, z.im - k * (z.re - min z.re d)⟩

/-- At the edge, a positive level requires strict exterior. At level zero
the other corner may lie on the curve. -/
def Clear (z : ℂ) (d : ℝ) : Prop :=
  0 ≤ d → z.im ≤ 0 ∧ (0 < d → z.im < 0)

theorem Clear.safe {z : ℂ} {d k : ℝ} (c : Clear z d) (nz : 0 ≤ d → z ≠ 0) (hk : 0 < k) :
    Safe (clipped z d k) := by
  by_cases h : min z.re d < 0
  · exact .inl h
  have h0 := le_of_not_gt h
  obtain ⟨a,b⟩ := le_min_iff.mp h0
  obtain ⟨i,j⟩ := c b
  apply Or.inr
  change z.im - k * (z.re - min z.re d) ≠ 0
  have n := mul_nonneg hk.le (sub_nonneg.mpr (min_le_left z.re d))
  rcases b.eq_or_lt with e|e
  · rw [← e,min_eq_right a,sub_zero]
    rcases a.eq_or_lt with r|r
    · rw [← r,mul_zero,sub_zero]
      exact fun h' => nz b (Complex.ext r.symm h')
    exact ne_of_lt (sub_neg_of_lt (lt_of_le_of_lt i (mul_pos hk r)))
  exact ne_of_lt (sub_neg_of_lt (lt_of_lt_of_le (j e) n))

theorem clipped_hit (F : Box → ℂ) (d k : Box → ℝ)
    (cf : Continuous F) (cd : Continuous d) (ck : Continuous k) (pk : ∀ p, 0 < k p)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (ini : ∀ u : I, (F (u,0)).re ≤ d (u,0))
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Clear (F (u,v)) (d (u,v)))
    (finish : ∀ u : I, Clear (F (u,1)) (d (u,1))) :
    ∃ p, (0 ≤ d p ∧ F p = 0) ∨ (d p = 0 ∧ 0 < (F p).re ∧ (F p).im = k p * (F p).re) := by
  by_cases nz : ∀ p, 0 ≤ d p → F p ≠ 0
  case neg =>
    push_neg at nz
    obtain ⟨p,h⟩ := nz
    exact ⟨p,.inl h⟩
  let H := fun p => clipped (F p) (d p) (k p)
  have ch : Continuous H := by
    have c := (Complex.continuous_re.comp cf).min cd
    have b := (Complex.continuous_im.comp cf).sub (ck.mul ((Complex.continuous_re.comp cf).sub c))
    refine ((Complex.continuous_ofReal.comp c).add
      ((Complex.continuous_ofReal.comp b).mul (continuous_const (y := Complex.I)))).congr ?_
    intro p
    apply Complex.ext <;> simp [H,clipped]
  have ini' : (fun u => bearing (H (u,0))) = (fun u => bearing (F (u,0))) := by
    funext u
    congr 1
    apply Complex.ext <;> simp [H,clipped,min_eq_left (ini u)]
  have side (u : I) (hu : u = 0 ∨ u = 1) (v : I) : Safe (H (u,v)) := by
    exact (ends u hu v).safe (nz _) (pk _)
  obtain ⟨u,v,h⟩ := hit H ch (ini'.symm ▸ start) side
    (fun s => (finish s).safe (nz _) (pk _))
  have a : min (F (u,v)).re (d (u,v)) = 0 := congrArg Complex.re h
  have b : (F (u,v)).im - k (u,v) * ((F (u,v)).re - min (F (u,v)).re (d (u,v))) = 0 :=
    congrArg Complex.im h
  rw [a,sub_zero] at b
  refine ⟨(u,v),?_⟩
  rcases le_or_gt (F (u,v)).re (d (u,v)) with e | e
  · have hd : 0 ≤ d (u,v) := a ▸ min_le_right (F (u,v)).re (d (u,v))
    rw [min_eq_left e] at a
    rw [a,mul_zero,sub_zero] at b
    exact .inl ⟨hd,Complex.ext a b⟩
  · rw [min_eq_right e.le] at a
    exact .inr ⟨a,a ▸ e,sub_eq_zero.mp b⟩


def Zone (F : Box → ℂ) (d : Box → ℝ) : Set Box :=
  {p | d p = 0 ∧ 0 ≤ (F p).re ∧ 0 ≤ (F p).im}

theorem spanning (F : Box → ℂ) (d : Box → ℝ) (cf : Continuous F) (cd : Continuous d)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (ini : ∀ u : I, (F (u,0)).re ≤ d (u,0))
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Clear (F (u,v)) (d (u,v)))
    (finish : ∀ u : I, Clear (F (u,1)) (d (u,1))) :
    (∃ p, 0 ≤ d p ∧ F p = 0) ∨ ∃ S ⊆ Zone F d, IsCompact S ∧ IsConnected S ∧
      (∃ p ∈ S, (F p).im = 0) ∧ (∃ p ∈ S, (F p).re = 0) := by
  apply or_iff_not_imp_left.mpr
  intro nz
  by_contra bad
  have ca := Complex.continuous_re.comp cf
  have cb := Complex.continuous_im.comp cf
  have compact : IsCompact (Zone F d) :=
    ((isClosed_eq cd continuous_const).inter ((isClosed_le continuous_const ca).inter
      (isClosed_le continuous_const cb))).isCompact
  obtain ⟨f,cf',one,zero,bin,bnd⟩ := RayEscape.mask compact
    (isClosed_eq cb (continuous_const (y := (0:ℝ))))
    (isClosed_eq ca (continuous_const (y := (0:ℝ)))) bad
  let N := fun p => |(F p).im| + f p + |d p| + max (-(F p).re) 0
  let D := fun p => |(F p).re| + 1 - f p
  have pd (p : Box) : 0 < D p := by
    unfold D
    rcases (abs_nonneg (F p).re).eq_or_lt with e|e
    · have z := zero p (abs_eq_zero.mp e.symm)
      linarith
    linarith [(bnd p).2]
  have pn (p : Box) : 0 < N p := by
    unfold N
    have a := abs_nonneg (F p).im
    have b := abs_nonneg (d p)
    have c := (bnd p).1
    have e := le_max_right (-(F p).re) (0:ℝ)
    by_contra! h
    have r : 0 ≤ (F p).re := by linarith [le_max_left (-(F p).re) (0:ℝ)]
    have i : (F p).im = 0 := abs_eq_zero.mp (by linarith)
    have j : d p = 0 := abs_eq_zero.mp (by linarith)
    have x := one p ⟨j,r,le_of_eq i.symm⟩ i
    linarith
  have cn : Continuous N :=
    ((cb.abs.add cf').add cd.abs).add (ca.neg.max continuous_const)
  have cD : Continuous D := (ca.abs.add continuous_const).sub cf'
  obtain ⟨p,h|⟨e,a,b⟩⟩ := clipped_hit F d (fun p => N p / D p) cf cd
    (cn.div cD (fun p => (pd p).ne')) (fun p => div_pos (pn p) (pd p)) start ini ends finish
  · exact nz ⟨p,h⟩
  have i : 0 < (F p).im := b.symm ▸ mul_pos (div_pos (pn p) (pd p)) a
  have z : p ∈ Zone F d := ⟨e,a.le,i.le⟩
  have j := (eq_div_iff (pd p).ne').mp (b.trans (div_mul_eq_mul_div _ _ _))
  dsimp [N,D] at j
  rw [abs_of_pos i,abs_of_pos a,e,abs_zero,max_eq_right (neg_nonpos.mpr a.le)] at j
  rcases bin p z with t|t <;> rw [t] at j <;> linarith


theorem Clear.down {z : ℂ} {s t : ℝ} (h : Clear z s) (le : t ≤ s) : Clear z t :=
  fun pos => ⟨(h (pos.trans le)).1,fun p => (h (pos.trans le)).2 (p.trans_le le)⟩

def Track (F : Box → ℂ) (d k : Box → ℝ) : Set Box :=
  {p | 0 ≤ d p ∧ 0 ≤ (F p).re ∧ (F p).im = k p * (F p).re}

/-- A connected set for a prescribed ratio runs from the initial edge
to an actual level-zero contact. Path connectedness is not asserted. -/
theorem carry (F : Box → ℂ) (d k : Box → ℝ)
    (cf : Continuous F) (cd : Continuous d) (ck : Continuous k) (pk : ∀ p, 0 < k p)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (ini : ∀ u : I, (F (u,0)).re ≤ d (u,0))
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Clear (F (u,v)) (d (u,v)))
    (finish : ∀ u : I, Clear (F (u,1)) (d (u,1))) :
    (∃ p, 0 ≤ d p ∧ F p = 0) ∨ ∃ S ⊆ Track F d k, IsCompact S ∧ IsConnected S ∧
      (∃ p ∈ S, d p = 0) ∧ (∃ p ∈ S, p.2 = 0) := by
  apply or_iff_not_imp_left.mpr
  intro nz
  by_contra bad
  have ca := Complex.continuous_re.comp cf
  have cb := Complex.continuous_im.comp cf
  have compact : IsCompact (Track F d k) :=
    ((isClosed_le continuous_const cd).inter ((isClosed_le continuous_const ca).inter
      (isClosed_eq cb (ck.mul ca)))).isCompact
  obtain ⟨f,cf',one,zero,bin,bnd⟩ := RayEscape.mask compact
    (isClosed_eq cd (continuous_const (y := (0:ℝ))))
    (isClosed_eq (continuous_snd (X := I)) (continuous_const (y := (0:I)))) bad
  let l := fun p => d p - f p * (|d p| + 1)
  have cl : Continuous l := cd.sub (cf'.mul (cd.abs.add continuous_const))
  have le (p) : l p ≤ d p := sub_le_self _ (mul_nonneg (bnd p).1 (by positivity))
  have init (u : I) : (F (u,0)).re ≤ l (u,0) := by
    simpa [l,zero (u,0) rfl] using ini u
  obtain ⟨p,h|⟨e,a,b⟩⟩ := clipped_hit F l k cf cl ck pk start init
    (fun u hu v => (ends u hu v).down (le _)) (fun u => (finish u).down (le _))
  · exact nz ⟨p,h.1.trans (le p),h.2⟩
  have q : 0 ≤ d p := e ▸ le p
  have hp : p ∈ Track F d k := ⟨q,a.le,b⟩
  unfold l at e
  rcases bin p hp with t|t
  · rw [t,zero_mul,sub_zero] at e
    exact zero_ne_one (t.symm.trans (one p hp e))
  · rw [t,abs_of_nonneg q] at e
    linarith

end SquarePeg.GapDeformation
