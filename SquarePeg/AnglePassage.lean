import SquarePeg.PivotPassage
import SquarePeg.ClopenSupport

/-! # Positive local degree and the marked diagonal

The lifted Jordan domain and the computation of its signed degree are
paper inputs. The old angular cuts on B and C are absent.
-/
noncomputable section
namespace SquarePeg.AnglePassage
open Set LocalDegree

variable {K : Type*} [MetricSpace K] [CompactSpace K]

/-- A positive clopen piece can be found arbitrarily close to this component. -/
def PositiveAt (d : Weight K ℤ) (p : K) : Prop :=
  ∀ U : Set K, IsOpen U → connectedComponent p ⊆ U →
    ∃ V : Set K, IsClopen V ∧ V ⊆ U ∧ 0 < d.val V

theorem positive_local (d : Weight K ℤ) (pos : 0 < d.val univ) :
    ∃ p, PositiveAt d p := by
  by_contra h
  let small := fun U : Set K => ∀ V : Set K, IsClopen V → V ⊆ U → d.val V ≤ 0
  let cover := fun S : Set K => ∃ U : Set K, IsClopen U ∧ S ⊆ U ∧ small U
  have hall : cover univ := by
    apply (isCompact_univ : IsCompact (univ : Set K)).induction_on (p := cover)
    · refine ⟨∅,isClopen_empty,Subset.rfl,?_⟩
      intro V _ hv
      rw [Set.eq_empty_of_subset_empty hv,d.empty]
    · rintro S T st ⟨U,c,s,n⟩
      exact ⟨U,c,st.trans s,n⟩
    · rintro S T ⟨U,c,s,n⟩ ⟨V,b,t,m⟩
      refine ⟨U ∪ V,c.union b,union_subset_union s t,?_⟩
      intro W w sub
      have hd : Disjoint (W ∩ U) (W \ U) :=
        disjoint_left.mpr fun _ f g => g.2 f.2
      have e := d.add _ _ (w.inter c) (w.diff c) hd
      rw [inter_union_diff] at e
      rw [e]
      exact add_nonpos (n _ (w.inter c) inter_subset_right)
        (m _ (w.diff c) (diff_subset_iff.mpr sub))
    · intro p _
      have no : ¬ PositiveAt d p := fun yes => h ⟨p,yes⟩
      unfold PositiveAt at no
      push_neg at no
      obtain ⟨U,o,s,f⟩ := no
      obtain ⟨V,c,v,sub⟩ := RelativePhase.clopen_neighborhood o s
      exact ⟨V,mem_nhdsWithin_of_mem_nhds (c.isOpen.mem_nhds v),V,c,Subset.rfl,
        fun W w j => f W w (j.trans sub)⟩
  obtain ⟨U,_,s,n⟩ := hall
  exact (not_le_of_gt pos) (n univ isClopen_univ s)

omit [CompactSpace K] in
theorem meets {d : Weight K ℤ} {p : K} (hp : PositiveAt d p)
    {F : Set K} (closed : IsClosed F)
    (miss : ∀ V, IsClopen V → Disjoint V F → d.val V ≤ 0) :
    (connectedComponent p ∩ F).Nonempty := by
  by_contra h
  obtain ⟨V,c,s,v⟩ := hp _ closed.isOpen_compl (fun y hy hf => h ⟨y,hy,hf⟩)
  exact (not_le_of_gt v) (miss V c (disjoint_left.mpr fun _ yh => s yh))

open scoped Classical

/-- On a finite initial slice the actual sum on the component is positive. -/
theorem finite_charge {d : Weight K ℤ} {p : K} (hp : PositiveAt d p)
    (I : Finset K) (w : K → ℤ)
    (calcSum : ∀ U : Set K, IsClopen U → d.val U = ∑ y ∈ I with y ∈ U, w y) :
    0 < ∑ y ∈ I with y ∈ connectedComponent p, w y := by
  let R := (I : Set K) \ connectedComponent p
  have closed : IsClosed R := I.finite_toSet.diff.isClosed
  obtain ⟨U,cu,sub,hu⟩ := hp _ closed.isOpen_compl (fun _ h t => t.2 h)
  by_cases e : p ∈ U
  · have eq : I.filter (fun y => y ∈ U) =
        I.filter (fun y => y ∈ connectedComponent p) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1,Classical.byContradiction fun no => sub h.2 ⟨h.1,no⟩⟩,
        fun h => ⟨h.1,cu.connectedComponent_subset e h.2⟩⟩
    rwa [calcSum U cu,eq] at hu
  · have eq : I.filter (fun y => y ∈ U) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro y h
      obtain ⟨hi,hy⟩ := Finset.mem_filter.mp h
      exact sub hy ⟨hi,fun hc => cu.compl.connectedComponent_subset e hc hy⟩
    rw [calcSum U cu,eq,Finset.sum_empty] at hu
    exact (lt_irrefl _ hu).elim

/-- In degrees, the boundary phase is one of the two prescribed levels. -/
def ArmPhase (p : ℝ) : Prop := p = 0 ∨ p = 216

theorem forbidden_phase {x z : ℝ} {j : ℤ}
    (hx : x = 351 ∨ x = 225) (hz : ArmPhase z) (e : z = x+360*j) : False := by
  by_cases h : j < 0
  · have a : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    rcases hx with h|h <;> rcases hz with h'|h' <;> linarith
  · have a : (0:ℝ) ≤ j := by exact_mod_cast (show 0 ≤ j by omega)
    rcases hx with h|h <;> rcases hz with h'|h' <;> linarith

/-- At B = 0 or C = 0 the phase of the remaining mark is impossible. -/
theorem lost_mark {a q z : ℝ} {k j : ℤ} (ha : ArmPhase a) (hz : ArmPhase z)
    (l : 0 ≤ q) (r : q ≤ 216)
    (pair : (a-q = 90+360*k ∧ z = q+225+360*j) ∨
      (a-q = -90+360*k ∧ z = q+135+360*j)) : False := by
  have kl : (-1:ℝ) < k := by
    rcases pair with h|h <;> rcases ha with h'|h' <;> linarith [h.1]
  have kr : (k:ℝ) < 1 := by
    rcases pair with h|h <;> rcases ha with h'|h' <;> linarith [h.1]
  have i : (-1:ℤ) < k := by exact_mod_cast kl
  have o : k < 1 := by exact_mod_cast kr
  rw [show k = 0 by omega] at pair
  norm_num at pair
  rcases pair with ⟨h,e⟩|⟨h,e⟩
  · exact forbidden_phase (x := q+225) (Or.inl (by rcases ha with f|f <;> linarith)) hz e
  · exact forbidden_phase (x := q+135) (Or.inr (by rcases ha with f|f <;> linarith)) hz e

theorem collapsed_limit {x : ℝ} {j : ℤ} (l : 180 ≤ x) (r : x ≤ 216)
    (same : x = 360*j) : False := by
  by_cases h : j ≤ 0
  · have a : (j:ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · have a : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    linarith

/-- At A = -t Q, the two off-axis marks are mirror images. -/
theorem negative_frame {A B C Q : ℂ} {t : ℝ}
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A))
    (neg : A = -(t:ℂ)*Q) :
    2*B = ((1-t:ℂ)-Complex.I*(1+t))*Q ∧
    2*C = ((1-t:ℂ)+Complex.I*(1+t))*Q := by
  have link : 2*B = (1-Complex.I)*Q+(1+Complex.I)*A := by
    linear_combination (Complex.I-1)*corner + (Complex.I-1)*tri +
      (B-A)*Complex.I_sq
  rw [neg] at link corner
  constructor
  · linear_combination link
  · linear_combination -link - 2*corner

theorem angle_margin {t : ℝ} (pt : 0 < t) : |1-t| < 1+t := by
  rw [abs_lt]
  constructor <;> linarith

/-- Neither off-axis lift is within the allowed reversal of the opposite ray. -/
theorem separated_ray {b z L : ℝ} {j : ℤ} (l : L < b) (r : b < 180-L)
    (ray : z = b+360*j ∨ z = -b+360*j) : L < |z-180| := by
  by_cases hj : j ≤ 0
  · have a : (j:ℝ) ≤ 0 := by exact_mod_cast hj
    rcases ray with e|e <;> linarith [neg_le_abs (z-180)]
  · have a : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    rcases ray with e|e <;> linarith [le_abs_self (z-180)]

/-- Radius bounds at the opposite ray give a strict clearance
even if the proposed angular threshold is attained. -/
theorem radius_margin {t R : ℝ} (pos : 0 < R) (lo : 1/R < t) (hi : t < R) :
    1/R < min t (1/t) := by
  have pt : 0 < t := lt_trans (by positivity) lo
  exact lt_min lo (one_div_lt_one_div_of_lt pt hi)

theorem observer_margin {t r R : ℝ} (pos : 0 < R)
    (lower : 1/R ≤ r) (seg : r < t) (upper : t < R) :
    1/R < min t (1/t) :=
  radius_margin pos (lower.trans_lt seg) upper

/-- The coordinate is negative on departure and positive on arrival. -/
structure Mark where
  pos : ℝ
  angle : ℝ

def Fold (L : ℝ) (U V : Mark) : Prop :=
  U.pos < V.pos → (V.pos ≤ 0 → V.angle ≤ U.angle + L) ∧
    (0 ≤ U.pos → U.angle ≤ V.angle + L)

def FourOrder (A B X C : Mark) : Prop :=
  (A.pos < B.pos ∧ B.pos < X.pos ∧ X.pos < C.pos) ∨
  (B.pos < X.pos ∧ X.pos < C.pos ∧ C.pos < A.pos) ∨
  (X.pos < C.pos ∧ C.pos < A.pos ∧ A.pos < B.pos) ∨
  (C.pos < A.pos ∧ A.pos < B.pos ∧ B.pos < X.pos)

/-- Contribution at turn h from the lifted outward-ray argument. -/
def ray (R : Mark) (h : ℤ) : ℤ :=
  if h < 0 ∨ (h = 0 ∧ R.pos ≤ 0) then 1 else 0

theorem ray_nonneg (R : Mark) (h : ℤ) : 0 ≤ ray R h := by
  unfold ray
  split <;> decide

theorem b_index {k j : ℤ} {B : Mark} (hk : 1 ≤ k)
    (count : (∑ n ∈ Finset.Icc (1:ℤ) k, ray B (n-j)) = 0) :
    j ≤ 0 ∨ (j = 1 ∧ 0 < B.pos) := by
  have e := (Finset.sum_eq_zero_iff_of_nonneg
    (fun n (_ : n ∈ Finset.Icc (1:ℤ) k) => ray_nonneg B (n-j))).mp count 1
    (Finset.mem_Icc.mpr ⟨le_rfl,hk⟩)
  unfold ray at e
  split at e
  · contradiction
  · rename_i no
    by_cases p : B.pos ≤ 0
    · left
      simp only [p,and_true] at no
      omega
    · exact or_iff_not_imp_left.mpr fun _ => ⟨by omega,lt_of_not_ge p⟩

theorem c_index {k j : ℤ} {C : Mark}
    (count : (∑ n ∈ Finset.Icc (0:ℤ) k, ray C (n-j)) = 1) :
    0 ≤ k ∧ 0 ≤ j ∧ (j = 0 → C.pos ≤ 0) ∧ (1 ≤ k → j ≤ 1) := by
  have low : 0 ≤ k := by
    by_contra! nh
    rw [Finset.Icc_eq_empty_of_lt nh, Finset.sum_empty] at count
    contradiction
  have yes : 0 < j ∨ (j = 0 ∧ C.pos ≤ 0) := by
    by_contra no
    have e : ∀ n ∈ Finset.Icc (0:ℤ) k, ray C (n-j) = 0 := by
      intro n hn
      have h := (Finset.mem_Icc.mp hn).1
      apply if_neg
      rintro (l|⟨l,p⟩)
      · exact no (Or.inl (by omega))
      · by_cases q : j = 0
        · exact no (Or.inr ⟨q,p⟩)
        · exact no (Or.inl (by omega))
    rw [Finset.sum_eq_zero e] at count
    contradiction
  refine ⟨low,by omega,fun e => (yes.resolve_left (by omega)).2,?_⟩
  intro high
  by_contra! more
  have sub : ({0,1} : Finset ℤ) ⊆ Finset.Icc 0 k := by
    intro n hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    exact Finset.mem_Icc.mpr (by omega)
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun n => ray C (n-j))
    sub (fun n _ _ => ray_nonneg C (n-j))
  have u : ray C (0-j) = 1 := if_pos (Or.inl (by omega))
  have v : ray C (1-j) = 1 := if_pos (Or.inl (by omega))
  rw [count,Finset.sum_insert (by simp),Finset.sum_singleton,u,v] at bound
  omega

/-- Geometry and signed-ray inputs at a putative angular exit.
The final two inequalities are winding bounds from the outward rays at Q. -/
structure ExitData (A B X C : Mark) (b L : ℝ) (k i j : ℤ) where
  angleA : A.angle = 180+360*k
  angleB : B.angle = -b+360*i
  angleC : C.angle = b+360*j
  base : 45 ≤ L
  left : L < b
  right : b < 180-L
  atWall : 0 ≤ k → X.angle = 180
  order : 0 ≤ k → FourOrder A B X C
  ab : Fold L A B
  bx : Fold L B X
  xc : Fold L X C
  ca : Fold L C A
  countB : 1 ≤ k → (∑ n ∈ Finset.Icc (1:ℤ) k, ray B (n-i)) = 0
  countC : (∑ n ∈ Finset.Icc (0:ℤ) k, ray C (n-j)) = 1
  windBC : ℤ
  windCA : ℤ
  seedBC : windBC = 0
  seedCA : windCA = 0
  lowerBC : B.angle < -L → L < C.angle → 1 ≤ windBC
  lowerCA : k = 0 → C.pos ≤ 0 → 0 < A.pos → L < C.angle → C.angle < 180-L →
    1 ≤ windCA

/-- A single calculation excludes the lower cut (k = -1), the aligned
lift (k = 0), and all higher turns. It uses only weak fold bounds. -/
theorem no_exit {A B X C : Mark} {b L : ℝ} {k i j : ℤ}
    (d : ExitData A B X C b L k i j) : False := by
  obtain ⟨hk,hj,outC,highC⟩ := c_index d.countC
  have hx := d.atWall hk
  have order := d.order hk
  have cp : L < C.angle := by
    have r : (0:ℝ) ≤ j := by exact_mod_cast hj
    linarith [d.angleC,d.left]
  have hi : 1 ≤ i := by
    by_contra! e
    have f : (i:ℝ) ≤ 0 := by exact_mod_cast (show i ≤ 0 by omega)
    have t := d.lowerBC (by linarith [d.left,d.angleB]) cp
    rw [d.seedBC] at t
    omega
  have bp : 180+L < B.angle := by
    have e : (1:ℝ) ≤ i := by exact_mod_cast hi
    linarith [d.right,d.angleB]
  by_cases high : 1 ≤ k
  · obtain ⟨ei,ib⟩ := (b_index high (d.countB high)).resolve_left (by omega)
    have ax : 540 ≤ A.angle := by
      have z : (1:ℝ) ≤ k := by exact_mod_cast high
      linarith [d.angleA]
    have cb : C.angle < 540-L := by
      have z : (j:ℝ) ≤ 1 := by exact_mod_cast highC high
      linarith [d.right,d.angleC]
    have bb : B.angle < 360-L := by
      have h := d.angleB
      rw [ei] at h
      norm_num at h
      linarith [d.left]
    have before : ¬ B.pos < X.pos := fun t => by
      linarith [(d.bx t).2 ib.le]
    have middle : ¬ (C.pos < A.pos ∧ A.pos < B.pos) := by
      rintro ⟨ca,ab⟩
      rcases le_total A.pos 0 with p|p
      · linarith [(d.ca ca).1 p]
      · linarith [(d.ab ab).2 p]
    rcases order with ⟨_,t,_⟩|⟨t,_,_⟩|⟨_,u,v⟩|⟨_,_,t⟩
    · exact before t
    · exact before t
    · exact middle ⟨u,v⟩
    · exact before t
  · have eq : k = 0 := by omega
    have ha : A.angle = 180 := by simpa [eq] using d.angleA
    have left : ¬ (A.pos < B.pos ∧ B.pos < X.pos) := by
      rintro ⟨ab,bx⟩
      rcases le_total B.pos 0 with p|p
      · linarith [(d.ab ab).1 p]
      · linarith [(d.bx bx).2 p]
    have right : ¬ (X.pos < C.pos ∧ C.pos < A.pos) := by
      rintro ⟨xc,ca⟩
      have low : C.angle ≤ 180+L := by
        rcases le_total C.pos 0 with p|p
        · linarith [(d.xc xc).1 p]
        · linarith [(d.ca ca).2 p]
      have z : j = 0 := by
        by_contra ne
        have one : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
        linarith [d.angleC,d.left]
      have small : C.angle < 180-L := by
        have h := d.angleC
        rw [z] at h
        norm_num at h
        linarith [d.right]
      have ia : 0 < A.pos := by
        by_contra! p
        linarith [(d.ca ca).1 p]
      have bad := d.lowerCA eq (outC z) ia cp small
      rw [d.seedCA] at bad
      omega
    rcases order with ⟨u,v,_⟩|⟨_,u,v⟩|⟨u,v,_⟩|⟨_,u,v⟩
    · exact left ⟨u,v⟩
    · exact right ⟨u,v⟩
    · exact right ⟨u,v⟩
    · exact left ⟨u,v⟩

theorem side_and_diagonals {A B C Q : ℂ}
    (tri : C-A = Complex.I*(B-A)) (corner : Q = B+(C-A)) :
    ‖C-A‖ = ‖B-A‖ ∧ ‖Q-B‖ = ‖B-A‖ ∧ ‖Q-C‖ = ‖B-A‖ ∧
    ‖Q-A‖ = Real.sqrt 2 * ‖B-A‖ ∧ ‖C-B‖ = Real.sqrt 2 * ‖B-A‖ := by
  have h : ‖C-A‖ = ‖B-A‖ := by rw [tri,norm_mul,Complex.norm_I,one_mul]
  refine ⟨h,?_,?_,?_,?_⟩
  · rw [corner,add_sub_cancel_left,h]
  · rw [show Q-C = B-A by linear_combination corner]
  · rw [show Q-A = (1+Complex.I)*(B-A) by linear_combination corner+tri,
      PivotPassage.norm_pos_ray]
  · rw [show C-B = -((1-Complex.I)*(B-A)) by linear_combination tri,
      norm_neg,PivotPassage.norm_neg_ray]

/-- If the marked point, rather than A, reaches the negative ray,
the diagonal relation places A farther along the very same ray. -/
theorem extend_ray {A X Q : ℂ} {s r : ℝ}
    (hs : 0 < s) (lt : s < 1) (hr : 0 < r)
    (seg : X = (1-(s:ℂ))*A+s*Q) (rayX : X = -(r:ℂ)*Q) :
    ∃ t : ℝ, r < t ∧ 0 < t ∧ A = -(t:ℂ)*Q := by
  have large : r < (r+s)/(1-s) := (lt_div_iff₀ (by linarith : 0 < 1-s)).mpr
    (by nlinarith [mul_pos hr hs])
  refine ⟨_,large,hr.trans large,?_⟩
  push_cast
  have nz : (1:ℂ)-s ≠ 0 := by
    exact_mod_cast (show (1:ℝ)-s ≠ 0 by linarith)
  field_simp
  linear_combination rayX - seg

/-- In the limit of a collision away from the pivot the marked point
also coalesces, since the diagonal tends to zero. -/
theorem observer_bound {A X Q : ℂ} {s : ℝ} (hs : 0 ≤ s) (lt : s ≤ 1)
    (seg : X = (1-(s:ℂ))*A+s*Q) : ‖X-Q‖ ≤ ‖A-Q‖ := by
  rw [show X-Q = ((1-s:ℝ):ℂ)*(A-Q) by push_cast; linear_combination seg,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-s)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- The same positively supported component meets the seed and contains
an actual square, conditional on the paper degree and ray inputs. -/
theorem positive_contact (d : Weight K ℤ) (pos : 0 < d.val univ)
    {I J : Set K} (ci : IsClosed I) (cj : IsClosed J)
    (start : ∀ V, IsClopen V → Disjoint V I → d.val V = 0)
    (balance : ∀ V, IsClopen V → Disjoint V J → d.val V = 0)
    {G : Set ℂ} {A B C Q : K → ℂ} (ca : Continuous A) (cb : Continuous B)
    (marks : ∀ t, A t ∈ G ∧ B t ∈ G ∧ C t ∈ G)
    (tri : ∀ t, C t-A t = Complex.I*(B t-A t))
    (corner : ∀ t, Q t = B t+(C t-A t))
    (sep : ∀ t, A t ≠ B t)
    (X : K → ℂ)
    (segment : ∀ t ∈ J, Q t ∉ G →
      ∃ s : ℝ, 0 < s ∧ s < 1 ∧ X t = (1-(s:ℂ))*A t+s*Q t)
    (exit : ∀ t ∈ J, Q t ∉ G → ∃ r : ℝ, 0 < r ∧
      (A t = -(r:ℂ)*Q t ∨ X t = -(r:ℂ)*Q t))
    (counts : ∀ t ∈ J, Q t ∉ G → ∀ r : ℝ, 0 < r →
      A t = -(r:ℂ)*Q t →
      2*B t = ((1-r:ℂ)-Complex.I*(1+r))*Q t →
      2*C t = ((1-r:ℂ)+Complex.I*(1+r))*Q t →
      ∃ a b x c beta L k i j, Nonempty (ExitData a b x c beta L k i j)) :
    ∃ p, PositiveAt d p ∧ IsCompact (connectedComponent p) ∧
      IsConnected (connectedComponent p) ∧ (connectedComponent p ∩ I).Nonempty ∧
      (∃ r : ℝ, 0 < r ∧ ∀ t ∈ connectedComponent p, r ≤ ‖B t-A t‖) ∧
      (∃ t ∈ connectedComponent p, Q t ∈ G) ∧ Exchange.HasCenteredSquare G := by
  obtain ⟨p,hp⟩ := positive_local d pos
  obtain ⟨t,ht,hj⟩ := meets hp cj (fun V c s => (balance V c s).le)
  have q : Q t ∈ G := by
    by_contra no
    have opp : ∃ r : ℝ, 0 < r ∧ A t = -(r:ℂ)*Q t := by
      obtain ⟨r,hr,e|e⟩ := exit t hj no
      · exact ⟨r,hr,e⟩
      · obtain ⟨s,hs,h1,line⟩ := segment t hj no
        obtain ⟨l,_,hl,eq⟩ := extend_ray hs h1 hr line e
        exact ⟨l,hl,eq⟩
    obtain ⟨r,hr,eq⟩ := opp
    obtain ⟨bl,cl⟩ := negative_frame (tri t) (corner t) eq
    obtain ⟨_,_,_,_,_,_,_,_,_,⟨data⟩⟩ := counts t hj no r hr eq bl cl
    exact no_exit data
  have nz : C t-B t ≠ 0 := by
    rw [← norm_pos_iff,(side_and_diagonals (tri t) (corner t)).2.2.2.2]
    exact mul_pos (by positivity) (norm_pos_iff.mpr (sub_ne_zero.mpr (sep t).symm))
  obtain ⟨a,b,c⟩ := marks t
  have ck : IsCompact (connectedComponent p) := isClosed_connectedComponent.isCompact
  exact ⟨p,hp,ck,isConnected_connectedComponent,meets hp ci (fun V o s => (start V o s).le),
    PivotPassage.component_floor ck ⟨t,ht⟩ ca.continuousOn cb.continuousOn
      (fun y _ => sep y),⟨t,ht,q⟩,
    SpiralSupportWall.partner_square a b c q nz (Or.inl (tri t)) (corner t)⟩
end SquarePeg.AnglePassage
