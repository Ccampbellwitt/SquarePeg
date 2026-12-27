import SquarePeg.BoxWinding
import SquarePeg.RotateBox
import SquarePeg.InvariantFour

/-!
# A protected invariant continuum of actual parallelograms

At β = 1/2 a cyclic shift of the labels advances the first diagonal
mean by a quarter turn. Its effect on the two remaining coordinates is
a clockwise quarter turn of the square. Transport the domain around
this quarter turn and multiply the midpoint mismatch by a rotating
half turn. The resulting end maps agree. An alternating scalar test
has opposite end values, contradicting the odd initial winding if it
never vanishes on the midpoint solutions.
-/

noncomputable section
namespace SquarePeg.BalancedContinuum
open Set Real Mirror AlignedIncidence ChartBundle PolygonChart
  DiagonalMeans InvariantFour Grid
open scoped unitInterval

variable {γ : ℝ → ℂ} {q : Four} {p : Box} {s : ℝ}

def corners (γ : ℝ → ℂ) (s : ℝ) (p : Box) : Four :=
  ((γ (a s (1/2) p), γ (b s (1/2) p)),
   (γ (d s (1/2) p), γ (c s (1/2) p)))

def defect (q : Four) : ℂ := q.1.2 + q.2.2 - q.1.1 - q.2.1

theorem continuous_defect : Continuous defect := by
  unfold defect
  fun_prop

theorem defect_corners (γ : ℝ → ℂ) (s : ℝ) (p : Box) :
    defect (corners γ s p) = mismatch γ s (1/2) p := rfl

theorem defect_rot (q : Four) : defect (rot q) = -defect q := by
  unfold defect rot
  dsimp
  abel

def balanced (γ : ℝ → ℂ) : Set Four :=
  {q | defect q = 0 ∧ ∃ (s : ℝ) (p : Box), corners γ s p = q}

theorem corners_rotate (hp : Function.Periodic γ 1) (s : ℝ) (p : Box) :
    corners γ (s+1/4) (p.2,unitInterval.symm p.1) = rot (corners γ s p) := by
  have e₁ : a (s+1/4) (1/2) (p.2,unitInterval.symm p.1) = b s (1/2) p := by
    simp only [a,b,unitInterval.coe_symm_eq]
    ring
  have e₂ : b (s+1/4) (1/2) (p.2,unitInterval.symm p.1) = d s (1/2) p := by
    simp only [b,d,unitInterval.coe_symm_eq]
    ring
  have e₃ : d (s+1/4) (1/2) (p.2,unitInterval.symm p.1) = c s (1/2) p := by
    simp only [d,c,unitInterval.coe_symm_eq]
    ring
  have e₄ : c (s+1/4) (1/2) (p.2,unitInterval.symm p.1) = a s (1/2) p + 1 := by
    simp only [c,a,unitInterval.coe_symm_eq]
    ring
  rw [corners,e₁,e₂,e₃,e₄,hp]
  rfl

theorem balanced_rot (hp : Function.Periodic γ 1) (hq : q ∈ balanced γ) :
    rot q ∈ balanced γ := by
  obtain ⟨h,s,p,rfl⟩ := hq
  exact ⟨by rw [defect_rot,h,neg_zero],_,_,corners_rotate hp s p⟩

private theorem corners_period (D : ChartData γ) (s : ℝ) (p : Box) (n : ℤ) :
    corners γ (s+n) p = corners γ s p := by
  have e₁ : a (s+n) (1/2) p = a s (1/2) p + n := by unfold a; ring
  have e₂ : b (s+n) (1/2) p = b s (1/2) p + n := by unfold b; ring
  have e₃ : d (s+n) (1/2) p = d s (1/2) p + n := by unfold d; ring
  have e₄ : c (s+n) (1/2) p = c s (1/2) p + n := by unfold c; ring
  simp only [corners,e₁,e₂,e₃,e₄,D.periodic_int]

theorem compact_balanced (D : ChartData γ) : IsCompact (balanced γ) := by
  let v : Cube → Four := fun x => corners γ x.1 x.2
  have cv : Continuous v := by
    have hc := D.cont
    unfold v corners a b c d
    fun_prop
  have e : balanced γ = range v ∩ {q | defect q = 0} := by
    ext q
    constructor
    · rintro ⟨hz,s,p,rfl⟩
      let t : I := ⟨Int.fract s,unitInterval.fract_mem s⟩
      refine ⟨⟨(t,p),?_⟩,hz⟩
      change corners γ (Int.fract s) p = _
      rw [← corners_period D _ p ⌊s⌋,Int.fract_add_floor]
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨h,x.1,x.2,rfl⟩
  rw [e]
  exact (isCompact_range cv).inter_right (isClosed_eq continuous_defect continuous_const)

theorem genuine (D : ChartData γ) (hq : q ∈ balanced γ) :
    Genuine (range γ) q ∧ q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧
      q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 := by
  obtain ⟨h,s,p,rfl⟩ := hq
  have hβ : (1/2 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hz : mismatch γ s (1/2) p = 0 := h
  obtain ⟨u,v,w,z⟩ := ordered hβ (zero_inside D hβ hz) s
  unfold mismatch at hz
  refine ⟨⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,?_,?_,?_⟩,
    ?_,?_,?_,?_⟩
  · dsimp only [corners]
    linear_combination hz
  all_goals
    dsimp only [corners]
    apply D.inj <;> linarith only [u,v,w,z]

/-- One positive floor for all six distances in the entire balanced set. -/
def separation (q : Four) : ℝ :=
  min (min ‖q.1.1-q.1.2‖ ‖q.1.1-q.2.1‖)
    (min (min ‖q.1.1-q.2.2‖ ‖q.1.2-q.2.1‖)
      (min ‖q.1.2-q.2.2‖ ‖q.2.1-q.2.2‖))

theorem protected_scale (D : ChartData γ) :
    ∃ δ > (0:ℝ), ∀ q ∈ balanced γ, δ ≤ separation q := by
  obtain ⟨p,_,e⟩ := exists_zero_of_chart D 0 (β := 1/2) (by norm_num)
  have ne : (balanced γ).Nonempty := ⟨corners γ 0 p,e,0,p,rfl⟩
  have c : Continuous separation := by unfold separation; fun_prop
  obtain ⟨v,hv,hm⟩ := (compact_balanced D).exists_isMinOn ne c.continuousOn
  refine ⟨separation v,?_,fun _ hu => hm hu⟩
  obtain ⟨⟨_,_,_,_,_,h₃,h₄⟩,h₁,h₂,h₅,h₆⟩ := genuine D hv
  simp only [separation,lt_min_iff,norm_pos_iff,sub_ne_zero]
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩

private def track (γ : ℝ → ℂ) (x : Cube) : Four :=
  corners γ ((x.1:ℝ)/4) (RotateBox.frame x.1 x.2)

private theorem continuous_track (hc : Continuous γ) : Continuous (track γ) := by
  have cf : Continuous (fun x : Cube => RotateBox.frame x.1 x.2) :=
    RotateBox.continuous_frame
  have cc : Continuous (fun p : ℝ × Box => corners γ p.1 p.2) := by
    unfold corners a b c d
    fun_prop
  have cs : Continuous (fun x : Cube => (x.1:ℝ)/4) := by fun_prop
  exact cc.comp (cs.prodMk cf)

private theorem track_start (γ : ℝ → ℂ) (p : Box) :
    track γ (0,p) = corners γ 0 p := by
  simp only [track,RotateBox.start,show ((0 : I) : ℝ) = 0 from rfl,zero_div]

private theorem track_end (hp : Function.Periodic γ 1) (p : Box) :
    track γ (1,p) = rot (track γ (0,p)) := by
  rw [track_start,track]
  change corners γ (1/4) (RotateBox.frame 1 p) = _
  rw [RotateBox.finish,← zero_add (1/4 : ℝ),corners_rotate hp]

private def phase (t : I) : ℂ := Complex.exp ((π : ℂ) * t * Complex.I)

private def test (γ : ℝ → ℂ) (x : Cube) : ℂ :=
  phase x.1 * defect (track γ x)

private theorem test_zero (x : Cube) :
    test γ x = 0 ↔ defect (track γ x) = 0 := by
  rw [test,phase,mul_eq_zero,or_iff_right (Complex.exp_ne_zero _)]

private theorem test_initial (γ : ℝ → ℂ) :
    BoxWinding.initial (test γ) = mismatch γ 0 (1/2) := by
  funext p
  simp only [BoxWinding.initial,test,track_start,defect_corners,phase,
    show ((0 : I) : ℝ) = 0 from rfl,Complex.ofReal_zero,mul_zero,zero_mul,
    Complex.exp_zero,one_mul]

/-- Every continuous alternating scalar has an actual balanced zero. -/
theorem alternating (D : ChartData γ) (h : Four → ℝ) (ch : Continuous h)
    (flip : ∀ q, h (rot q) = -h q) :
    ∃ q ∈ balanced γ, h q = 0 := by
  have cf := continuous_track D.cont
  have ct : Continuous (test γ) := by
    apply Continuous.mul _ (continuous_defect.comp cf)
    unfold phase
    fun_prop
  have nz : ∀ x, test γ x = 0 → Inside x.2 := by
    intro x e
    apply RotateBox.interior (t := x.1)
    exact zero_inside D (β := 1/2) (s := (x.1:ℝ)/4) (by norm_num) ((test_zero x).mp e)
  have same (j k : I) : test γ (1,j,k) = test γ (0,j,k) := by
    simp only [test,track_end D.periodic,defect_rot,phase,
      show ((0 : I) : ℝ) = 0 from rfl,show ((1 : I) : ℝ) = 1 from rfl,
      Complex.ofReal_zero,Complex.ofReal_one,mul_zero,zero_mul,mul_one,
      Complex.exp_zero,Complex.exp_pi_mul_I,one_mul,neg_mul,neg_neg]
  have anti (j k : I) : h (track γ (1,j,k)) = -h (track γ (0,j,k)) := by
    rw [track_end D.periodic,flip]
  have ht : circulation (BoxWinding.initial (test γ)) = -(2*π) := by
    rw [test_initial,boundary_turn D _ (by norm_num)]
  obtain ⟨x,ex,hx⟩ := BoxWinding.alternating_zero ct (ch.comp cf) nz same anti ht
  exact ⟨track γ x,⟨(test_zero x).mp ex,_,_,rfl⟩,hx⟩

theorem continuum (D : ChartData γ) :
    ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧ S ⊆ balanced γ ∧
      ∀ q ∈ S, rot q ∈ S :=
  InvariantFour.invariant_continuum (compact_balanced D)
    (fun _ => balanced_rot D.periodic) (alternating D)

/-- The original circle embedding is arbitrary. All six pairwise
distances in one compact invariant family have a common positive floor. -/
theorem protected_continuum {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    ∃ (S : Set Four) (δ : ℝ), 0 < δ ∧ IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, Genuine (range Γ) q ∧ δ ≤ separation q) ∧
      ∀ q ∈ S, rot q ∈ S := by
  obtain ⟨γ,e,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  obtain ⟨S,cs,ks,hs,rs⟩ := continuum D
  obtain ⟨δ,hd,hδ⟩ := protected_scale D
  rw [← e]
  exact ⟨S,δ,hd,cs,ks,fun q hq => ⟨(genuine D (hs hq)).1,hδ q (hs hq)⟩,rs⟩

end SquarePeg.BalancedContinuum
end
