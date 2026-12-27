import SquarePeg.GapSlice
import SquarePeg.TurnCycle

/-!
# A conserved index on arbitrary prescribed gap slices

Use four pieces. In piece zero the first mean runs from zero to
(1−β)/2. The final frame exchanges the labels and changes β to
1−β. Each subsequent piece rotates every tuple in the preceding
piece for the complementary spacing.
-/

noncomputable section
namespace SquarePeg.GapCycle
open Set Real Filter ChartBundle PolygonChart DiagonalMeans Grid
  InvariantFour BalancedContinuum TurnIndex GapSlice
open scoped unitInterval

variable {γ : ℝ → ℂ} {β : ℝ}

def phase (t : I) : ℂ := Complex.exp ((π:ℂ) * t * Complex.I)

def startQuad (γ : ℝ → ℂ) (β : ℝ) (x : Cube) : Four :=
  quad γ ((1-β) * x.1 / 2) β (RotateBox.frame x.1 x.2)

def advance (v : ℂ × Four) : ℂ × Four := (v.1,rot v.2)

def sector (γ : ℝ → ℂ) : ℕ → ℝ → Cube → ℂ × Four
  | 0, β, x => (phase x.1 * defect (startQuad γ β x),startQuad γ β x)
  | j+1, β, x => advance (sector γ j (1-β) x)

theorem sector_four (γ : ℝ → ℂ) (β : ℝ) (x : Cube) :
    sector γ 4 β x = sector γ 0 β x := by
  simp only [sector,sub_sub_cancel]
  rfl

theorem sector_start (γ : ℝ → ℂ) (β : ℝ) (p : Box) :
    sector γ 0 β (0,p) = (mismatch γ 0 β p, quad γ 0 β p) := by
  simp only [sector,phase,startQuad,RotateBox.start,show ((0:I):ℝ) = 0 from rfl,
    Complex.ofReal_zero,mul_zero,zero_mul,zero_div,Complex.exp_zero,one_mul,defect_quad]

theorem sector_end (D : ChartData γ) (i : ℕ) (β : ℝ) (p : Box) :
    sector γ i β (1,p) = sector γ (i+1) β (0,p) := by
  induction i generalizing β with
  | zero =>
    have h : startQuad γ β (1,p) = rot (quad γ 0 (1-β) p) := by
      simpa only [startQuad,RotateBox.finish,show ((1:I):ℝ) = 1 from rfl,
        mul_one,zero_add,sub_sub_cancel,turn] using turn_rot D.periodic 0 (1-β) p
    rw [sector,h,defect_rot,sector,sector_start]
    simp only [phase,show ((1:I):ℝ) = 1 from rfl,Complex.ofReal_one,mul_one,
      Complex.exp_pi_mul_I,neg_one_mul,neg_neg,advance,defect_quad]
  | succ i ih =>
    rw [sector,ih]
    conv_rhs => rw [sector]

theorem continuous_sector (hc : Continuous γ) (i : ℕ) :
    Continuous (fun z : ℝ × Cube => sector γ i z.1 z.2) := by
  induction i with
  | zero =>
    have c : Continuous (fun z : ℝ × Cube => startQuad γ z.1 z.2) := by
      have cf : Continuous (fun z : ℝ × Cube => RotateBox.frame z.2.1 z.2.2) :=
        RotateBox.continuous_frame.comp continuous_snd
      have cq : Continuous (fun z : ℝ × ℝ × Box => quad γ z.1 z.2.1 z.2.2) := by
        unfold quad a b c d
        fun_prop
      have cs : Continuous (fun z : ℝ × Cube => (1-z.1)*(z.2.1:ℝ)/2) := by fun_prop
      exact cq.comp (cs.prodMk (continuous_fst.prodMk cf))
    simp only [sector]
    exact (Continuous.mul (by unfold phase; fun_prop) (continuous_defect.comp c)).prodMk c
  | succ i ih =>
    have co : Continuous (fun z : ℝ × Cube => sector γ i (1-z.1) z.2) :=
      ih.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
    exact co.fst.prodMk (continuous_rot.comp co.snd)

theorem sector_zero (D : ChartData γ) (i : ℕ) (hb : β ∈ Ioo (0:ℝ) 1)
    (x : Cube) (hz : (sector γ i β x).1 = 0) :
    (sector γ i β x).2 ∈ roots γ β ∧ Inside x.2 := by
  induction i generalizing β with
  | zero =>
    change phase x.1 * defect (startQuad γ β x) = 0 at hz
    have h := (mul_eq_zero.mp hz).resolve_left (Complex.exp_ne_zero _)
    exact ⟨⟨h,_,_,rfl⟩, RotateBox.interior (t := x.1)
      (zero_inside D (s := (1-β)*x.1/2) hb h)⟩
  | succ i ih =>
    have hb' : 1-β ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_lt_self _ hb.1⟩
    obtain ⟨h,hi⟩ := ih hb' hz
    have r := rotated D h
    rw [sub_sub_cancel] at r
    exact ⟨r,hi⟩

/-- Test a full cycle of actual tuples. The test is arbitrary on
degenerate quadruples, which are excluded from all defect zeros. -/
def piece (γ : ℝ → ℂ) (β : ℝ) (g : Four → ℂ) (i : ℕ) (x : Cube) : Value :=
  ((sector γ i β x).1,g (sector γ i β x).2)

theorem safe (D : ChartData γ) {g : Four → ℂ} (hb : β ∈ Ioo (0:ℝ) 1)
    (hn : ∀ q ∈ roots γ β, g q ≠ 0) (i : ℕ) : Safe (piece γ β g i) := by
  intro x hx
  obtain ⟨hq,hp⟩ := sector_zero D i hb x hx
  exact ⟨hn _ hq,hp⟩

theorem move_test (D : ChartData γ) {b : I → ℝ} {g : I × Four → ℂ}
    (cb : Continuous b) (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1) (cg : Continuous g)
    (hn : ∀ t, ∀ q ∈ roots γ (b t), g (t,q) ≠ 0)
    (h : charged (piece γ (b 0) (fun q => g (0,q)))) :
    charged (piece γ (b 1) (fun q => g (1,q))) := by
  let H : ℕ → Hyper → Value :=
    fun i x => piece γ (b x.1) (fun q => g (x.1,q)) i x.2
  have ch (i) : Continuous (H i) := by
    have c : Continuous (fun x : Hyper => sector γ i (b x.1) x.2) :=
      (continuous_sector D.cont i).comp ((cb.comp continuous_fst).prodMk continuous_snd)
    exact c.fst.prodMk (cg.comp (continuous_fst.prodMk c.snd))
  have join (i) : wall (H i) 1 = wall (H (i+1)) 0 := by
    funext x
    simp only [wall,H,piece,sector_end D]
  have last : H 4 = H 0 := by
    funext x
    simp only [H,piece,sector_four]
  exact propagate (H := H) ch (fun i t => safe D (g := fun q => g (t,q)) (hb t) (hn t) i)
    join last h

theorem constant_impossible {g : Four → ℂ} {z : ℂ}
    (h : charged (piece γ β g)) (he : ∀ q, g q = z) : False :=
  no_constant h (fun _ _ => he _)

theorem weight_start (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1) (g : Four → ℂ) :
    ∀ᶠ n : ℕ in atTop, weight (fun _ => 1) (piece γ β g 0) n 0 = -1 := by
  let F : Cube → ℂ := fun x => (sector γ 0 β x).1
  have c : Continuous F :=
    ((continuous_sector D.cont 0).comp (f := fun x : Cube => (β,x))
      (continuous_const.prodMk continuous_id)).fst
  have nz (x) (e : F x = 0) : Inside x.2 := (sector_zero D 0 hb x e).2
  have start : BoxWinding.initial F = mismatch γ 0 β := by
    funext p
    simp only [BoxWinding.initial,F,sector_start]
  filter_upwards [eventually_gt_atTop (0:ℕ),BoxWinding.initial_sum c nz] with n hn he
  have e : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, faceCurl F n 0 j k) =
      -(2 * π) := by
    rw [start,boundary_turn D _ hb] at he
    exact (initial_face_sum F hn).trans he
  simp only [weight,flux,one_mul,div_eq_mul_inv,← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  change (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, faceCurl F n 0 j k) / (2*π) = -1
  rw [e,neg_div,div_self (by positivity : (2:ℝ)*π ≠ 0)]

theorem charged_balanced (D : ChartData γ) {g : Four → ℂ} (cg : Continuous g)
    (flip : ∀ q, g (rot q) = -g q) (hn : ∀ q ∈ roots γ (1/2), g q ≠ 0) :
    charged (piece γ (1/2) g) := by
  have hb : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
  have shift (i) : piece γ (1/2) g (i+1) = reflect ∘ piece γ (1/2) g i := by
    funext x
    simp only [piece,Function.comp_apply,sector,advance,reflect,flip,
      show (1:ℝ)-1/2 = 1/2 by norm_num]
  have c : Continuous (piece γ (1/2) g 0) := by
    have h : Continuous (sector γ 0 (1/2)) :=
      (continuous_sector D.cont 0).comp (f := fun x : Cube => ((1/2:ℝ),x))
        (continuous_const.prodMk continuous_id)
    exact h.fst.prodMk (cg.comp h.snd)
  refine charged_of_quarter (G := piece γ (1/2) g) c (safe D hb hn 0) ?_ shift (weight_start D hb g)
  intro j k
  calc
    _ = piece γ (1/2) g (0+1) (0,j,k) := by
      simp only [piece,sector_end D]
    _ = _ := by rw [shift]; rfl

/-- The whole four-piece index is two modulo four at any prescribed
spacing reachable without a zero of the alternating test. -/
theorem charged_slice (D : ChartData γ) {g : Four → ℂ} (cg : Continuous g)
    (flip : ∀ q, g (rot q) = -g q) {l : ℝ} (hl : 0 < l)
    (hb : β ∈ Icc l (1-l)) (hn : ∀ q ∈ band γ l, g q ≠ 0) :
    charged (piece γ β g) := by
  let b := fun t : I => (1-(t:ℝ)) * (1/2) + (t:ℝ) * β
  have cb : Continuous b := by unfold b; fun_prop
  have h (t : I) : b t ∈ Icc l (1-l) := by
    have lc : l ≤ 1/2 := by linarith [hb.1,hb.2]
    have rc : (1:ℝ)/2 ≤ 1-l := by linarith
    have ht := t.property
    unfold b
    exact convex_Icc l (1-l) ⟨lc,rc⟩ hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have e₀ : b 0 = 1/2 := by simp [b]
  have e₁ : b 1 = β := by simp [b]
  have init : charged (piece γ (b 0) g) := by
    rw [e₀]
    apply charged_balanced D cg flip
    intro q hq
    exact hn q ⟨_,e₀ ▸ h 0,hq⟩
  rw [← e₁]
  exact move_test D (g := fun z => g z.2) cb (fun t => interior_of_band hl (h t))
    (cg.comp continuous_snd) (fun t q hq => hn q ⟨_,h t,hq⟩) init

end SquarePeg.GapCycle
end
