import SquarePeg.DiagonalFibers

/-! A common C section for the two gap rows. Intersection reciprocity
uses argument change on disjoint rectangles. Only the endpoint winding
readings, the subdivision and the common intersection labels are inputs. -/

noncomputable section
namespace SquarePeg.FoldTransport
open Real Mirror LocalDegree TurningSectors
open scoped unitInterval

def predict (c b : ℂ) := ((1-Complex.I)*b+(1+Complex.I)*c)/2

def recover (c a : ℂ) := a+Complex.I*(a-c)

theorem same_triangle (c a b : ℂ) : a = predict c b ↔ b = recover c a := by
  have e : Complex.I * Complex.I = -1 := Complex.I_mul_I
  constructor
  · rintro rfl
    unfold recover predict
    linear_combination (b/2-c/2) * e
  · rintro rfl
    unfold predict recover
    linear_combination (a/2-c/2) * e

/-- Counterclockwise boundary increment of (s,t) ↦ u(s) - v(t). -/
def box (u v : I → ℂ) :=
  (around u (v 0) - around u (v 1)) + (around v (u 1) - around v (u 0))

theorem box_swap (u v : I → ℂ) : box u v = -box v u := by
  unfold box
  ring

theorem box_zero {u v : I → ℂ} (cu : Continuous u) (cv : Continuous v)
    (apart : ∀ s t, u s ≠ v t) : box u v = 0 := by
  have rev (s : I) : change (fun t => u s - v t) = around v (u s) := by
    have c : Clear (fun t => v t - u s) :=
      ⟨cv.sub continuous_const,fun t => sub_ne_zero.mpr (apart s t).symm⟩
    simpa only [neg_sub,around] using c.neg
  have h := rectangle (f := fun z => u z.1 - v z.2)
    ((cu.comp continuous_fst).sub (cv.comp continuous_snd))
    (fun z => sub_ne_zero.mpr (apart z.1 z.2))
  change around u (v 0) + change (fun t => u 1 - v t) =
    change (fun t => u 0 - v t) + around u (v 1) at h
  rw [rev,rev] at h
  unfold box
  linarith

/-- A positive loop cut into finitely many pieces, including all gaps.
Only the first n paths are used. The final vertex closes the loop. -/
structure Chain where
  n : ℕ
  arc : ℕ → I → ℂ
  cont : ∀ i, Continuous (arc i)
  pt : ℕ → ℂ
  start : ∀ i < n, arc i 0 = pt i
  stop : ∀ i < n, arc i 1 = pt (i+1)
  close : pt n = pt 0
  m : ℕ → ℤ

namespace Chain
variable (U V : Chain)

def total (q : ℂ) := ∑ i ∈ Finset.range U.n, around (U.arc i) q

def pairing := ∑ i ∈ Finset.range U.n, (U.m i : ℝ) *
  (V.total (U.arc i 1) - V.total (U.arc i 0))

theorem telescope (v : I → ℂ) :
    ∑ i ∈ Finset.range U.n, box (U.arc i) v = U.total (v 0) - U.total (v 1) := by
  have h : ∑ i ∈ Finset.range U.n, (around v (U.arc i 1) - around v (U.arc i 0)) = 0 := by
    calc
      _ = ∑ i ∈ Finset.range U.n, (around v (U.pt (i+1)) - around v (U.pt i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [U.stop i (Finset.mem_range.mp hi),U.start i (Finset.mem_range.mp hi)]
      _ = 0 := by
        rw [Finset.sum_range_sub (fun i => around v (U.pt i)),U.close,sub_self]
  unfold box total
  rw [Finset.sum_add_distrib,h,add_zero,Finset.sum_sub_distrib]

theorem expand :
    U.pairing V = ∑ i ∈ Finset.range U.n, ∑ k ∈ Finset.range V.n,
      (U.m i : ℝ) * box (U.arc i) (V.arc k) := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_sum]
  have h : ∑ k ∈ Finset.range V.n, box (U.arc i) (V.arc k) =
      -∑ k ∈ Finset.range V.n, box (V.arc k) (U.arc i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun _ _ => box_swap _ _)
  rw [h,V.telescope,neg_sub]

/-- Different multiplicities are allowed in the same cluster.
No ordering of the intersections in the two parametrizations is required. -/
theorem reciprocity
    (matchAt : ∀ i < U.n, ∀ k < V.n, ∀ s t, U.arc i s = V.arc k t → U.m i = V.m k) :
    U.pairing V = -V.pairing U := by
  rw [U.expand V,V.expand U]
  conv_rhs => rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_neg,← box_swap]
  by_cases h : U.m i = V.m k
  · rw [h]
  have z := box_zero (U.cont i) (V.cont k)
    (fun s t e => h (matchAt i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk) s t e))
  rw [z,mul_zero,mul_zero]

end Chain

/-- The second coordinate runs from the high gap (0) to the low gap (1).
The first coordinate is the parameter of C. -/
abbrev Window := I × I

def low (t : I) : Window := (t,1)
theorem low_cont : Continuous low := continuous_id.prodMk continuous_const

/-- A subdivision on the common C section, in the positive order of
its moving mark. A final uncharged complementary arc may be represented
by a constant path at the last vertex. -/
structure Cut (U V : Chain) where
  f : Window → ℝ
  cf : Continuous f
  j : Zeros f → ℤ
  cj : Continuous j
  high : ∀ z : Zeros f, z.val.2 = 0 → j z = 0
  wall : ∀ z : Zeros f, z.val.1 = 1 → j z = 0
  p : ℕ → I → Window
  cp : ∀ i, Continuous (p i)
  v : ℕ → Window
  start : ∀ i < U.n, p i 0 = v i
  stop : ∀ i < U.n, p i 1 = v (i+1)
  label : ∀ i < U.n, ∀ t, ∀ h : f (p i t) = 0, j ⟨p i t,h⟩ = U.m i
  winding : ∀ i < U.n, U.m i ≠ 0 → ∀ t : I, t = 0 ∨ t = 1 →
    V.total (U.arc i t) = if f (p i t) ≤ 0 then 0 else 2*π

namespace Cut
variable {U V : Chain} (R : Cut U V)

def row : ℤ := degree R.cf R.cj low_cont

theorem segment (i : ℕ) (hi : i < U.n) :
    2*π*(degree R.cf R.cj (R.cp i) : ℝ) =
      (U.m i : ℝ) * (V.total (U.arc i 1) - V.total (U.arc i 0)) := by
  rw [degree_constant R.cf R.cj (R.cp i) (U.m i) (R.label i hi)]
  by_cases m : U.m i = 0
  · simp [m]
  rw [R.winding i hi m 1 (.inr rfl),R.winding i hi m 0 (.inl rfl)]
  split <;> split <;> push_cast <;> ring

theorem section_sum (P : Potential R.f) (e : ∀ z, P.jump z = R.j z) :
    U.pairing V = 2*π*(P.index (R.v 0) (R.v U.n) : ℝ) := by
  have h : ∑ i ∈ Finset.range U.n, degree R.cf R.cj (R.cp i) =
      P.index (R.v 0) (R.v U.n) := by
    calc
      _ = ∑ i ∈ Finset.range U.n, (P.value (R.v i) - P.value (R.v (i+1))) := by
        apply Finset.sum_congr rfl
        intro i hi
        have k := Finset.mem_range.mp hi
        rw [degree_eq R.cf R.cj (R.cp i) P e,R.start i k,R.stop i k]
        rfl
      _ = _ := by rw [Finset.sum_range_sub']; rfl
  rw [← h,Int.cast_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => (R.segment i (Finset.mem_range.mp hi)).symm)

/-- Conservation across the two uncharged faces. -/
theorem rotate_row (P : Potential R.f) (e : ∀ z, P.jump z = R.j z) :
    R.row = P.index (0,1) (0,0) := by
  have top : P.index (0,0) (1,0) = 0 :=
    P.index_zero R.cf (isPreconnected_range (continuous_id.prodMk continuous_const :
      Continuous (fun t : I => (t,(0:I))))) ⟨0,rfl⟩ ⟨1,rfl⟩
      (fun z hz => (e z).trans (R.high z (by obtain ⟨t,ht⟩ := hz; exact congrArg Prod.snd ht.symm)))
  have side : P.index (1,0) (1,1) = 0 :=
    P.index_zero R.cf (isPreconnected_range (fiber_cont (1:I))) ⟨0,rfl⟩ ⟨1,rfl⟩
      (fun z hz => (e z).trans (R.wall z (by obtain ⟨t,ht⟩ := hz; exact congrArg Prod.fst ht.symm)))
  unfold row
  rw [degree_eq R.cf R.cj low_cont P e]
  unfold low
  unfold Potential.index at side top ⊢
  omega

end Cut

/-- The common-C section runs in increasing b for the transformed B
loop D and increasing a for the A loop S. Only the former reverses
the gap. This compares the actual signed low rows, cluster by cluster. -/
theorem compare_rows {D S : Chain} (d : Cut D S) (s : Cut S D)
    (d0 : d.v 0 = (0,0)) (d1 : d.v D.n = (0,1))
    (s0 : s.v 0 = (0,1)) (s1 : s.v S.n = (0,0))
    (matchAt : ∀ i < D.n, ∀ k < S.n, ∀ u v, D.arc i u = S.arc k v → D.m i = S.m k) :
    d.row = s.row := by
  obtain ⟨P,hp⟩ := cylinder d.cf d.cj d.high
  obtain ⟨Q,hq⟩ := cylinder s.cf s.cj s.high
  have h := D.reciprocity S matchAt
  rw [d.section_sum P hp,s.section_sum Q hq,d0,d1,s0,s1,← mul_neg] at h
  have k : P.index (0,0) (0,1) = -Q.index (0,1) (0,0) := by
    have r := mul_left_cancel₀ two_pi_pos.ne' h
    exact_mod_cast r
  rw [d.rotate_row P hp,s.rotate_row Q hq]
  unfold Potential.index at k ⊢
  omega

/-- Read the same signed X-fiber on both projections. The base point
is indexed by B at fixed C, with zero off the selected base. -/
theorem marked_compare {D S : Chain} (d : Cut D S) (s : Cut S D)
    (d0 : d.v 0 = (0,0)) (d1 : d.v D.n = (0,1))
    (s0 : s.v 0 = (0,1)) (s1 : s.v S.n = (0,0))
    (c : ℂ) (b : ℕ → I → ℂ) (image : ∀ i < D.n, ∀ t, D.arc i t = predict c (b i t))
    {K : Type*} [MetricSpace K] {f : K × I → ℝ} (cf : Continuous f)
    {U : Set (Zeros f)} (cl : IsClopen U) (base : ℂ → K)
    (diag : ∀ i < D.n, ∀ t, (∃ k < S.n, ∃ u, S.arc k u = D.arc i t) →
      D.m i = DiagonalFibers.mass cf (base (b i t)) U)
    (side : ∀ k < S.n, ∀ u, (∃ i < D.n, ∃ t, D.arc i t = S.arc k u) →
      S.m k = degree cf (cl.continuous_indicator (DiagonalFibers.one_cont f))
        (fiber_cont (base (recover c (S.arc k u))))) :
    d.row = s.row := by
  apply compare_rows d s d0 d1 s0 s1
  intro i hi k hk t u h
  have e := (same_triangle c (S.arc k u) (b i t)).mp (h.symm.trans (image i hi t))
  rw [diag i hi t ⟨k,hk,u,h.symm⟩,side k hk u ⟨i,hi,t,h⟩,e,
    DiagonalFibers.mass_eq cf _ cl]

end SquarePeg.FoldTransport
