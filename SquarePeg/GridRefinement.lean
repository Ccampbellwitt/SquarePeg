import SquarePeg.EndpointNeighborhood
import SquarePeg.GridBoundary

/-! Refinement invariance of selected endpoint grid charge. The
boundary comparisons are needed only for the surviving coefficients. -/

noncomputable section
namespace SquarePeg.Grid
open Finset Real Filter Set DiagonalMeans BoxWinding
open scoped unitInterval Topology

theorem node_mul {n m j : ℕ} (hn : 0 < n) (hm : 0 < m) (hj : j ≤ n) :
    node (n*m) (j*m) = node n j := by
  apply Subtype.ext
  rw [node_val (Nat.mul_pos hn hm) (Nat.mul_le_mul_right m hj),node_val hn hj]
  push_cast
  have np : (n:ℝ) ≠ 0 := by positivity
  have mp : (m:ℝ) ≠ 0 := by positivity
  field_simp [np,mp] <;> ring

theorem refined_node_near {n m j l : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hj : j < n) (hl : l ≤ m) :
    dist (node (n*m) (j*m+l)) (node n j) ≤ 1/(n:ℝ) := by
  have hi : j*m+l ≤ n*m := calc
    j*m+l ≤ j*m+m := Nat.add_le_add_left hl _
    _ = (j+1)*m := by rw [Nat.add_mul,one_mul]
    _ ≤ n*m := Nat.mul_le_mul_right m hj
  change dist (node (n*m) (j*m+l) : ℝ) (node n j : ℝ) ≤ _
  rw [Real.dist_eq,node_val (Nat.mul_pos hn hm) hi,node_val hn hj.le]
  push_cast
  have np : (n:ℝ) ≠ 0 := by positivity
  have mp : (m:ℝ) ≠ 0 := by positivity
  rw [show ((j:ℝ)*(m:ℝ)+(l:ℝ))/((n:ℝ)*(m:ℝ))-(j:ℝ)/(n:ℝ) =
    (l:ℝ)/((n:ℝ)*(m:ℝ)) by field_simp [np,mp] <;> ring,
    abs_of_nonneg (by positivity)]
  calc
    _ ≤ (m:ℝ)/((n:ℝ)*(m:ℝ)) := div_le_div_of_nonneg_right
      (by exact_mod_cast hl) (by positivity)
    _ = _ := by field_simp [np,mp] <;> ring

theorem refined_corner_near {n m j k u v : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hj : j < n) (hk : k < n) (hu : u ≤ m) (hv : v ≤ m) :
    dist (node (n*m) (j*m+u),node (n*m) (k*m+v)) (node n j,node n k) ≤
      1/(n:ℝ) :=
  max_le (refined_node_near hn hm hj hu) (refined_node_near hn hm hk hv)

theorem block_curl_sum (M a b : ℕ) (u v : ℕ → ℕ → ℝ) :
    (∑ j ∈ range M, ∑ k ∈ range M,
      ((v (a+j+1) (b+k) - v (a+j) (b+k)) -
       (u (a+j) (b+k+1) - u (a+j) (b+k)))) =
      (∑ k ∈ range M, (v (a+M) (b+k) - v a (b+k))) -
      ∑ j ∈ range M, (u (a+j) (b+M) - u (a+j) b) := by
  simpa [curl₁,d₂,d₃,Nat.add_assoc] using
    face_sum M 0 (fun _ _ _ => 0) (fun _ j k => u (a+j) (b+k))
      (fun _ j k => v (a+j) (b+k))

theorem chain_delta_sum (M : ℕ) (f : ℕ → ℂ)
    (quiet : ∀ j, j < M → faceChange (f 0) (f j) (f 0) (f (j+1)) = 0) :
    (∑ j ∈ range M, delta (f j) (f (j+1))) = delta (f 0) (f M) := by
  have self : delta (f 0) (f 0) = 0 := by simp [delta]
  calc
    _ = ∑ j ∈ range M, (delta (f 0) (f (j+1)) - delta (f 0) (f j)) := by
      refine sum_congr rfl fun j hj => ?_
      have q := quiet j (mem_range.mp hj)
      unfold faceChange at q
      rw [self] at q
      linarith
    _ = _ := by
      simpa only [self,sub_zero] using sum_range_sub (fun j => delta (f 0) (f j)) M

theorem sum_range_blocks (n m : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range (n*m), f i) =
      ∑ j ∈ range n, ∑ l ∈ range m, f (j*m+l) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem sum_square_blocks (n m : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ i ∈ range (n*m), ∑ j ∈ range (n*m), f i j) =
      ∑ a ∈ range n, ∑ b ∈ range n, ∑ u ∈ range m, ∑ v ∈ range m,
        f (a*m+u) (b*m+v) := by
  calc
    _ = ∑ a ∈ range n, ∑ u ∈ range m, ∑ i ∈ range (n*m), f (a*m+u) i :=
      sum_range_blocks n m (fun i => ∑ j ∈ range (n*m), f i j)
    _ = ∑ a ∈ range n, ∑ u ∈ range m, ∑ b ∈ range n, ∑ v ∈ range m,
        f (a*m+u) (b*m+v) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
      exact sum_range_blocks n m (f (a*m+u))
    _ = _ := by
      apply sum_congr rfl
      intro a ha
      exact sum_comm

def aggregateU (m : ℕ) (u : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ l ∈ range m, u (j*m+l) (k*m)
def aggregateV (m : ℕ) (v : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  ∑ l ∈ range m, v (j*m) (k*m+l)

def curlAt (u v : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  (v (j+1) k - v j k) - (u j (k+1) - u j k)

theorem block_aggregate (m j k : ℕ) (u v : ℕ → ℕ → ℝ) :
    (∑ a ∈ range m, ∑ b ∈ range m, curlAt u v (j*m+a) (k*m+b)) =
      curlAt (aggregateU m u) (aggregateV m v) j k := by
  unfold curlAt
  rw [block_curl_sum m (j*m) (k*m) u v]
  simp [aggregateU,aggregateV,sum_sub_distrib,Nat.add_mul]

def weightedCells (N : ℕ) (P u v : ℕ → ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (N+1), ∑ k ∈ range (N+1), P j k * curlAt u v j k

theorem weightedCells_congr {N : ℕ} {P u v U V : ℕ → ℕ → ℝ}
    (vl : ∀ k, k < N+1 → P 0 k ≠ 0 → v 0 k = V 0 k)
    (vr : ∀ k, k < N+1 → P N k ≠ 0 → v (N+1) k = V (N+1) k)
    (vi : ∀ j k, j < N → k < N+1 → P j k - P (j+1) k ≠ 0 →
      v (j+1) k = V (j+1) k)
    (ub : ∀ j, j < N+1 → P j 0 ≠ 0 → u j 0 = U j 0)
    (ut : ∀ j, j < N+1 → P j N ≠ 0 → u j (N+1) = U j (N+1))
    (ui : ∀ j k, j < N+1 → k < N → P j k - P j (k+1) ≠ 0 →
      u j (k+1) = U j (k+1)) :
    weightedCells N P u v = weightedCells N P U V := by
  have prod {a b c : ℝ} (eq : a ≠ 0 → b = c) : a*b = a*c := by
    by_cases z : a = 0
    · simp [z]
    · rw [eq z]
  unfold weightedCells curlAt
  rw [weighted_face_boundary N P u v,weighted_face_boundary N P U V]
  apply congrArg₂ (fun a b : ℝ => a-b)
  · refine sum_congr rfl fun k hk => ?_
    rw [prod (vr k (mem_range.mp hk)),prod (vl k (mem_range.mp hk))]
    apply congrArg (fun s => P N k * V (N+1) k - P 0 k * V 0 k + s)
    exact sum_congr rfl fun j hj => prod (vi j k (mem_range.mp hj) (mem_range.mp hk))
  · refine sum_congr rfl fun j hj => ?_
    rw [prod (ut j (mem_range.mp hj)),prod (ub j (mem_range.mp hj))]
    apply congrArg (fun s => P j N * U j (N+1) - P j 0 * U j 0 + s)
    exact sum_congr rfl fun k hk => prod (ui j k (mem_range.mp hj) (mem_range.mp hk))

theorem block_masked_aggregate (n m : ℕ) (P P' u v : ℕ → ℕ → ℝ)
    (agree : ∀ j k a b, j < n → k < n → a < m → b < m →
      P' (j*m+a) (k*m+b) * curlAt u v (j*m+a) (k*m+b) =
        P j k * curlAt u v (j*m+a) (k*m+b)) :
    (∑ i ∈ range (n*m), ∑ j ∈ range (n*m), P' i j * curlAt u v i j) =
      ∑ j ∈ range n, ∑ k ∈ range n, P j k * curlAt (aggregateU m u) (aggregateV m v) j k := by
  rw [sum_square_blocks n m (fun i j => P' i j * curlAt u v i j)]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  calc
    _ = ∑ a ∈ range m, ∑ b ∈ range m, P j k * curlAt u v (j*m+a) (k*m+b) := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      exact agree j k a b (mem_range.mp hj) (mem_range.mp hk) (mem_range.mp ha) (mem_range.mp hb)
    _ = P j k * (∑ a ∈ range m, ∑ b ∈ range m, curlAt u v (j*m+a) (k*m+b)) := by
      simp_rw [mul_sum]
    _ = _ := by rw [block_aggregate]

def sampledMask (h : Box → ℝ) (n j k : ℕ) : ℝ :=
  if h (node n j,node n k) < 0 then 1 else 0

def edgeU (F : Box → ℂ) (n j k : ℕ) : ℝ :=
  delta (F (node n j,node n k)) (F (node n (j+1),node n k))
def edgeV (F : Box → ℂ) (n j k : ℕ) : ℝ :=
  delta (F (node n j,node n k)) (F (node n j,node n (k+1)))

def sliceFlux (F : Box → ℂ) (h : Box → ℝ) (n : ℕ) : ℝ :=
  maskedFaceFlux (fun p => F p.2) (fun p => h p.2) n 0

theorem sliceFlux_eq (F : Box → ℂ) (h : Box → ℝ) (n : ℕ) :
    sliceFlux F h n =
      ∑ j ∈ range n, ∑ k ∈ range n, sampledMask h n j k * curlAt (edgeU F n) (edgeV F n) j k := rfl

theorem uniform_refined_edges {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n m : ℕ, 0 < n → 0 < m → 1/(n:ℝ) < δ →
      (∀ j J k, J ≤ n → k < n → dist (node n J) (node n j) ≤ 1/(n:ℝ) →
        (¬ (h (node n j,node n k) < 0 ↔ h (node n J,node n k) < 0) ∨
          (h (node n j,node n k) < 0 ∧ (node n J = 0 ∨ node n J = 1))) →
        edgeV F n J k = aggregateV m (edgeV F (n*m)) J k) ∧
      (∀ j k K, j < n → K ≤ n → dist (node n K) (node n k) ≤ 1/(n:ℝ) →
        (¬ (h (node n j,node n k) < 0 ↔ h (node n j,node n K) < 0) ∨
          (h (node n j,node n k) < 0 ∧ (node n K = 0 ∨ node n K = 1))) →
        edgeU F n j K = aggregateU m (edgeU F (n*m)) j K) := by
  obtain ⟨δ,hd,loc⟩ := uniform_surviving_ball cf ch sep clear
  refine ⟨δ,hd,?_⟩
  intro n m hn hm hs
  constructor
  · intro j J k hJ hk near survive
    let a : Box := (node n j,node n k)
    let b : Box := (node n J,node n k)
    let p (l : ℕ) : Box := (node (n*m) (J*m),node (n*m) (k*m+l))
    have ab : dist b a < δ := by
      change max (dist (node n J) (node n j)) (dist (node n k) (node n k)) < δ
      rw [dist_self]
      exact max_lt (near.trans_lt hs) hd
    have sg : ¬ (h a < 0 ↔ h b < 0) ∨ (h a < 0 ∧ ¬ Inside b) := by
      rcases survive with diff | ⟨sel,wall⟩
      · exact Or.inl diff
      · refine Or.inr ⟨sel,?_⟩
        intro ins
        rcases wall with e | e
        · exact ins.1 e
        · exact ins.2.1 e
    have close (l : ℕ) (hl : l ≤ m) : dist (p l) a < δ := by
      change max (dist (node (n*m) (J*m)) (node n j))
        (dist (node (n*m) (k*m+l)) (node n k)) < δ
      rw [node_mul hn hm hJ]
      exact max_lt (near.trans_lt hs) ((refined_node_near hn hm hk hl).trans_lt hs)
    have q (l : ℕ) (hl : l < m) :
        faceChange (F (p 0)) (F (p l)) (F (p 0)) (F (p (l+1))) = 0 :=
      loc a b b ab ab sg _ _ _ _ (close 0 (Nat.zero_le _))
        (close l hl.le) (close 0 (Nat.zero_le _)) (close (l+1) hl)
    have first : p 0 = (node n J,node n k) := by
      simp [p,node_mul hn hm hJ,node_mul hn hm hk.le]
    have last : p m = (node n J,node n (k+1)) := by
      change (node (n*m) (J*m),node (n*m) (k*m+m)) = _
      rw [show k*m+m=(k+1)*m by simp [Nat.add_mul],node_mul hn hm hJ,node_mul hn hm hk]
    calc
      _ = delta (F (p 0)) (F (p m)) := by simp [edgeV,first,last]
      _ = ∑ l ∈ range m, delta (F (p l)) (F (p (l+1))) :=
        (chain_delta_sum m (fun l => F (p l)) q).symm
      _ = _ := by simp [aggregateV,edgeV,p,Nat.add_assoc]
  · intro j k K hj hK near survive
    let a : Box := (node n j,node n k)
    let b : Box := (node n j,node n K)
    let p (l : ℕ) : Box := (node (n*m) (j*m+l),node (n*m) (K*m))
    have ab : dist b a < δ := by
      change max (dist (node n j) (node n j)) (dist (node n K) (node n k)) < δ
      rw [dist_self]
      exact max_lt hd (near.trans_lt hs)
    have sg : ¬ (h a < 0 ↔ h b < 0) ∨ (h a < 0 ∧ ¬ Inside b) := by
      rcases survive with diff | ⟨sel,wall⟩
      · exact Or.inl diff
      · refine Or.inr ⟨sel,?_⟩
        intro ins
        rcases wall with e | e
        · exact ins.2.2.1 e
        · exact ins.2.2.2 e
    have close (l : ℕ) (hl : l ≤ m) : dist (p l) a < δ := by
      change max (dist (node (n*m) (j*m+l)) (node n j))
        (dist (node (n*m) (K*m)) (node n k)) < δ
      rw [node_mul hn hm hK]
      exact max_lt ((refined_node_near hn hm hj hl).trans_lt hs) (near.trans_lt hs)
    have q (l : ℕ) (hl : l < m) :
        faceChange (F (p 0)) (F (p l)) (F (p 0)) (F (p (l+1))) = 0 :=
      loc a b b ab ab sg _ _ _ _ (close 0 (Nat.zero_le _))
        (close l hl.le) (close 0 (Nat.zero_le _)) (close (l+1) hl)
    have first : p 0 = (node n j,node n K) := by
      simp [p,node_mul hn hm hj.le,node_mul hn hm hK]
    have last : p m = (node n (j+1),node n K) := by
      change (node (n*m) (j*m+m),node (n*m) (K*m)) = _
      rw [show j*m+m=(j+1)*m by simp [Nat.add_mul],node_mul hn hm hj,node_mul hn hm hK]
    calc
      _ = delta (F (p 0)) (F (p m)) := by simp [edgeU,first,last]
      _ = ∑ l ∈ range m, delta (F (p l)) (F (p (l+1))) :=
        (chain_delta_sum m (fun l => F (p l)) q).symm
      _ = _ := by simp [aggregateU,edgeU,p,Nat.add_assoc]

/-- Refinements preserve masked flux as soon as the coarse mesh is fine.
There is no lower bound on the refinement factor except positivity. -/
theorem sliceFlux_refinement {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N m : ℕ, 0 < m → 1/((N+1:ℕ):ℝ) < δ →
      sliceFlux F h ((N+1)*m) = sliceFlux F h (N+1) := by
  obtain ⟨δ₁,d₁,mask⟩ := uniform_subface_mask cf ch sep clear
  obtain ⟨δ₂,d₂,edges⟩ := uniform_refined_edges cf ch sep clear
  refine ⟨min δ₁ δ₂,lt_min d₁ d₂,?_⟩
  intro N m hm hs
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  have s₁ : 1/(n:ℝ) < δ₁ := hs.trans_le (min_le_left _ _)
  have s₂ : 1/(n:ℝ) < δ₂ := hs.trans_le (min_le_right _ _)
  let P := sampledMask h n
  let P' := sampledMask h (n*m)
  let u := edgeU F n
  let v := edgeV F n
  let u' := edgeU F (n*m)
  let v' := edgeV F (n*m)
  have agree (j k a b : ℕ) (hj : j < n) (hk : k < n) (ha : a < m) (hb : b < m) :
      P' (j*m+a) (k*m+b) * curlAt u' v' (j*m+a) (k*m+b) =
        P j k * curlAt u' v' (j*m+a) (k*m+b) := by
    let p (i l : ℕ) := (node (n*m) (j*m+i),node (n*m) (k*m+l))
    have close (i l : ℕ) (hi : i ≤ m) (hl : l ≤ m) :
        dist (p i l) (node n j,node n k) < δ₁ :=
      (refined_corner_near hn hm hj hk hi hl).trans_lt s₁
    have e := mask (node n j,node n k) (p a b) (p (a+1) b) (p a (b+1)) (p (a+1) (b+1))
      (close a b ha.le hb.le) (close (a+1) b ha hb.le)
      (close a (b+1) ha.le hb) (close (a+1) (b+1) ha hb)
    simpa [P,P',u',v',sampledMask,edgeU,edgeV,curlAt,faceChange,p,Nat.add_assoc] using e.symm
  have refined := block_masked_aggregate n m P P' u' v' agree
  obtain ⟨vv,uu⟩ := edges n m hn hm s₂
  have sel (j k : ℕ) (nz : P j k ≠ 0) : h (node n j,node n k) < 0 := by
    by_contra no
    exact nz (by simp [P,sampledMask,no])
  have diff (j k J K : ℕ) (nz : P j k-P J K ≠ 0) :
      ¬ (h (node n j,node n k) < 0 ↔ h (node n J,node n K) < 0) := by
    intro eq
    have same : P j k = P J K := if_congr eq rfl rfl
    exact nz (sub_eq_zero.mpr same)
  have comp : weightedCells N P u v = weightedCells N P (aggregateU m u') (aggregateV m v') := by
    apply weightedCells_congr
    · intro k hk nz
      exact vv 0 0 k (Nat.zero_le _) hk (by rw [dist_self]; positivity) (Or.inr ⟨sel 0 k nz,Or.inl (node_zero n)⟩)
    · intro k hk nz
      exact vv N (N+1) k le_rfl hk (node_step hn (Nat.lt_succ_self N)).le
        (Or.inr ⟨sel N k nz,Or.inr (node_last hn)⟩)
    · intro j k hj hk nz
      have hjn : j < n := Nat.lt_trans hj (Nat.lt_succ_self N)
      exact vv j (j+1) k hjn hk (node_step hn hjn).le (Or.inl (diff j k (j+1) k nz))
    · intro j hj nz
      exact uu j 0 0 hj (Nat.zero_le _) (by rw [dist_self]; positivity) (Or.inr ⟨sel j 0 nz,Or.inl (node_zero n)⟩)
    · intro j hj nz
      exact uu j N (N+1) hj le_rfl (node_step hn (Nat.lt_succ_self N)).le
        (Or.inr ⟨sel j N nz,Or.inr (node_last hn)⟩)
    · intro j k hj hk nz
      have hkn : k < n := Nat.lt_trans hk (Nat.lt_succ_self N)
      exact uu j k (k+1) hj hkn (node_step hn hkn).le (Or.inl (diff j k j (k+1) nz))
  calc
    sliceFlux F h (n*m) = weightedCells N P (aggregateU m u') (aggregateV m v') := by
      rw [sliceFlux_eq]
      exact refined
    _ = weightedCells N P u v := comp.symm
    _ = sliceFlux F h n := rfl

/-- Common refinement compares arbitrary sufficiently fine meshes, not
just those in a nested sequence. The common value is a whole turn. -/
theorem sliceFlux_stable {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ q : ℤ, ∀ᶠ n : ℕ in atTop, sliceFlux F h n = 2*π*(q:ℝ) := by
  obtain ⟨δ,hd,ref⟩ := sliceFlux_refinement cf ch sep clear
  have refine' (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (s : 1/(n:ℝ) < δ) :
      sliceFlux F h (n*m) = sliceFlux F h n := by
    cases n with
    | zero => omega
    | succ N => exact ref N m hm s
  obtain ⟨n₀,hn₀,h₀⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd))).exists
  obtain ⟨q,hq⟩ := maskedFaceFlux_turns (fun p => F p.2) (fun p => h p.2) n₀ 0
  refine ⟨q,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with n hn s
  have a := refine' n₀ n hn₀ hn h₀
  have b := refine' n n₀ hn hn₀ s
  rw [Nat.mul_comm n n₀] at b
  exact b.symm.trans (a.trans hq)

def pathU (F : Box → ℂ) (n j k : ℕ) : ℝ :=
  Mirror.change (F ∘ horizontalPath n j k)
def pathV (F : Box → ℂ) (n j k : ℕ) : ℝ :=
  Mirror.change (F ∘ verticalPath n j k)

/-- Actual oriented edge-chain circulation, written in forward-edge
coordinates. The zero coefficients make the readings of nonsurviving
edges irrelevant, even when those edges contain zeros. -/
def endpointBoundary (F : Box → ℂ) (h : Box → ℝ) (N : ℕ) : ℝ :=
  let P := sampledMask h (N+1)
  let U := pathU F (N+1)
  let V := pathV F (N+1)
  (∑ k ∈ range (N+1),
    (P N k * V (N+1) k - P 0 k * V 0 k +
      (∑ j ∈ range N, (P j k - P (j+1) k) * V (j+1) k))) -
  ∑ j ∈ range (N+1),
    (P j N * U j (N+1) - P j 0 * U j 0 +
      (∑ k ∈ range N, (P j k - P j (k+1)) * U j (k+1)))

/-- The angular grid equals actual continuous argument circulation
along its surviving oriented boundary chain. This is not yet the
identification of that chain with a Brouwer degree on a planar open set. -/
theorem sliceFlux_boundary {F : Box → ℂ} {h : Box → ℝ}
    (cf : Continuous F) (ch : Continuous h)
    (sep : ∀ x, F x = 0 → h x ≠ 0)
    (clear : ∀ x, F x = 0 → h x < 0 → Inside x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 1/((N+1:ℕ):ℝ) < δ →
      sliceFlux F h (N+1) = endpointBoundary F h N := by
  obtain ⟨δ,hd,edges⟩ := uniform_grid_surviving_paths cf ch sep clear
  refine ⟨δ,hd,?_⟩
  intro N hs
  let n := N+1
  have hn : 0 < n := Nat.succ_pos _
  let P := sampledMask h n
  obtain ⟨vv,uu⟩ := edges n hn hs
  have sel (j k : ℕ) (nz : P j k ≠ 0) : h (node n j,node n k) < 0 := by
    by_contra no
    exact nz (by simp [P,sampledMask,no])
  have diff (j k J K : ℕ) (nz : P j k-P J K ≠ 0) :
      ¬ (h (node n j,node n k) < 0 ↔ h (node n J,node n K) < 0) := by
    intro eq
    have same : P j k = P J K := if_congr eq rfl rfl
    exact nz (sub_eq_zero.mpr same)
  have veq (j J k : ℕ) (hk : k < n)
      (near : dist (node n J) (node n j) ≤ 1/(n:ℝ))
      (survive : ¬ (h (node n j,node n k) < 0 ↔ h (node n J,node n k) < 0) ∨
        (h (node n j,node n k) < 0 ∧ (node n J = 0 ∨ node n J = 1))) :
      edgeV F n J k = pathV F n J k := by
    simpa [edgeV,pathV,verticalPath] using (vv j J k hk near survive).2.symm
  have ueq (j k K : ℕ) (hj : j < n)
      (near : dist (node n K) (node n k) ≤ 1/(n:ℝ))
      (survive : ¬ (h (node n j,node n k) < 0 ↔ h (node n j,node n K) < 0) ∨
        (h (node n j,node n k) < 0 ∧ (node n K = 0 ∨ node n K = 1))) :
      edgeU F n j K = pathU F n j K := by
    simpa [edgeU,pathU,horizontalPath] using (uu j k K hj near survive).2.symm
  have comp : weightedCells N P (edgeU F n) (edgeV F n) =
      weightedCells N P (pathU F n) (pathV F n) := by
    apply weightedCells_congr
    · intro k hk nz
      exact veq 0 0 k hk (by rw [dist_self]; positivity) (Or.inr ⟨sel 0 k nz,Or.inl (node_zero n)⟩)
    · intro k hk nz
      exact veq N (N+1) k hk (node_step hn (Nat.lt_succ_self N)).le
        (Or.inr ⟨sel N k nz,Or.inr (node_last hn)⟩)
    · intro j k hj hk nz
      have hjn : j < n := Nat.lt_trans hj (Nat.lt_succ_self N)
      exact veq j (j+1) k hk (node_step hn hjn).le (Or.inl (diff j k (j+1) k nz))
    · intro j hj nz
      exact ueq j 0 0 hj (by rw [dist_self]; positivity) (Or.inr ⟨sel j 0 nz,Or.inl (node_zero n)⟩)
    · intro j hj nz
      exact ueq j N (N+1) hj (node_step hn (Nat.lt_succ_self N)).le
        (Or.inr ⟨sel j N nz,Or.inr (node_last hn)⟩)
    · intro j k hj hk nz
      have hkn : k < n := Nat.lt_trans hk (Nat.lt_succ_self N)
      exact ueq j k (k+1) hj (node_step hn hkn).le (Or.inl (diff j k j (k+1) nz))
  calc
    sliceFlux F h n = weightedCells N P (edgeU F n) (edgeV F n) := rfl
    _ = weightedCells N P (pathU F n) (pathV F n) := comp
    _ = endpointBoundary F h N := weighted_face_boundary N P (pathU F n) (pathV F n)


end SquarePeg.Grid
end
