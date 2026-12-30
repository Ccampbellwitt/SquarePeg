import SquarePeg.PhysicalSideIndex
import SquarePeg.DiagonalMeans

/-! Compute each nonzero multiplicity class of a physical side slice
by the actual boundary winding of a localized pair of residuals. -/

noncomputable section
namespace SquarePeg.PhysicalWinding
open Set Real LocalDegree PhysicalSideIndex FoldTransport Mirror
  AlignedIncidence DiagonalMeans
open scoped unitInterval Classical

/-- The cut points up. The reading on the cut is the left reading. -/
def branch (z : ℂ) : ℝ :=
  if z.re ≤ 0 then Complex.arg (-z) - π else Complex.arg z

private theorem exp_branch {z : ℂ} (nz : z ≠ 0) : Circle.exp (branch z) = bearing z := by
  unfold branch
  split
  · rw [Circle.exp_sub,div_eq_iff_eq_mul,← Complex.arg_neg_one]
    change bearing (-z) = bearing z * bearing (-1)
    rw [← bearing_mul nz (by simp),mul_neg_one]
  rfl

private theorem slit {z : ℂ} (nz : z ≠ 0) (h : 0 ≤ z.re) : z ∈ Complex.slitPlane := by
  rcases h.eq_or_lt with e|p
  · exact Or.inr fun k => nz (Complex.ext e.symm k)
  exact Or.inl p

/-- A scalar potential removes every jump, including intervals on
the cut. The endpoint correction records the branch convention. -/
theorem edge_change (z : I → ℂ) (cz : Continuous z) (nz : ∀ t, z t ≠ 0)
    (P : Potential (fun t => (z t).re))
    (j : ∀ t (ht : (z t).re = 0),
      P.jump ⟨t,ht⟩ = if 0 < (z t).im then 1 else 0) :
    change z = branch (z 1) - branch (z 0) - 2 * π * (P.index 0 1 : ℝ) := by
  have cn : ContinuousOn (fun t => Complex.arg (-z t)) {t | (z t).re ≤ 0} := by
    intro t ht
    have a : 0 ≤ (-z t).re := by rw [Complex.neg_re]; exact neg_nonneg.mpr ht
    exact ((Complex.continuousAt_arg (slit (neg_ne_zero.mpr (nz t)) a)).comp
      (f := fun t => -z t) (x := t) cz.neg.continuousAt).continuousWithinAt
  have cp : ContinuousOn (fun t => Complex.arg (z t)) {t | 0 ≤ (z t).re} := by
    intro t ht
    exact ((Complex.continuousAt_arg (slit (nz t) ht)).comp
      (f := z) (x := t) cz.continuousAt).continuousWithinAt
  have cast : Continuous (fun n : ℤ => (n : ℝ)) := continuous_of_discreteTopology
  let l (t : I) := branch (z t) + 2 * π * (P.value t : ℝ)
  have cl : Continuous l := by
    let a (t : I) := Complex.arg (-z t) - π + 2 * π * (P.neg t : ℝ)
    let b (t : I) := Complex.arg (z t) + 2 * π * (P.pos t : ℝ)
    have ca : ContinuousOn a {t | (z t).re ≤ 0} :=
      (cn.sub continuousOn_const).add (continuousOn_const.mul (cast.comp_continuousOn P.cn))
    have cb : ContinuousOn b {t | 0 ≤ (z t).re} :=
      cp.add (continuousOn_const.mul (cast.comp_continuousOn P.cp))
    have meet (t : I) (ht : (z t).re = 0) : a t = b t := by
      have k : P.neg t - P.pos t = if 0 < (z t).im then 1 else 0 := j t ht
      have i : (z t).im ≠ 0 := fun h => nz t (Complex.ext ht h)
      unfold a b
      rcases lt_or_gt_of_ne i with hi|hi
      · rw [if_neg (not_lt.mpr hi.le)] at k
        rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg hi,sub_eq_zero.mp k]
        ring
      rw [if_pos hi] at k
      have e : (P.neg t : ℝ) - (P.pos t : ℝ) = 1 := by exact_mod_cast k
      rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hi]
      linear_combination 2 * π * e
    apply (continuous_if_le (Complex.continuous_re.comp cz) continuous_const ca cb meet).congr
    intro t
    change (if (z t).re ≤ 0 then a t else b t) = _
    simp only [l,branch,Potential.value,a,b]
    split <;> rfl
  have r : Reads z l := by
    refine ⟨cl,fun t => ?_⟩
    unfold l
    rw [Circle.exp_add,exp_branch (nz t),Circle.exp_two_pi_mul_int,mul_one]
  rw [r.eval,Potential.index,Int.cast_sub]
  unfold l
  ring

theorem safe_edge (z : I → ℂ) (cz : Continuous z)
    (safe : ∀ t, (z t).re = 0 → (z t).im < 0) :
    change z = branch (z 1) - branch (z 0) := by
  have nz (t) : z t ≠ 0 := by
    intro e
    have h := safe t (by rw [e,Complex.zero_re])
    rw [e,Complex.zero_im] at h
    exact lt_irrefl _ h
  let P : Potential (fun t => (z t).re) :=
    ⟨fun _ => 0,fun _ => 0,continuousOn_const,continuousOn_const⟩
  have j (t : I) (ht : (z t).re = 0) :
      P.jump ⟨t,ht⟩ = if 0 < (z t).im then 1 else 0 := by
    rw [if_neg (not_lt.mpr (safe t ht).le)]
    exact sub_self (0 : ℤ)
  rw [edge_change z cz nz P j]
  simp [P,Potential.index,Potential.value]


variable {D : Collar} (L : Label D)

/-- A gate is prescribed only on f = 0 at or above the cutoff. -/
structure Gate (k : ℤ) where
  b : Window → ℝ
  cont : Continuous b
  sign : ∀ x : Kept D, b x.val.val = if L.m x = k then 1 else -1

theorem exists_gate (k : ℤ) : Nonempty (Gate L k) := by
  haveI : CompactSpace (Zeros D.f) :=
    isCompact_iff_compactSpace.mp (isClosed_eq D.cf continuous_const).isCompact
  haveI : CompactSpace (Kept D) :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const
      (D.cg.comp continuous_subtype_val)).isCompact
  let p : Kept D → Window := fun x => x.val.val
  have cp : Continuous p := continuous_subtype_val.comp continuous_subtype_val
  have inj : Function.Injective p := fun _ _ h => Subtype.ext (Subtype.ext h)
  let A := {x : Kept D | L.m x = k}
  have cl : IsClopen A :=
    (isClopen_discrete ({k} : Set ℤ)).preimage L.cm
  have s : Disjoint (p '' Aᶜ) (p '' A) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hx (inj e ▸ hy)
  obtain ⟨u,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
    (cl.compl.isClosed.isCompact.image cp).isClosed
    (cl.isClosed.isCompact.image cp).isClosed s
  refine ⟨⟨fun x => 2 * u x - 1,
    (continuous_const.mul u.continuous).sub continuous_const,?_⟩⟩
  intro x
  change 2 * u (p x) - 1 = _
  by_cases h : L.m x = k
  · rw [if_pos h,one (mem_image_of_mem p (show x ∈ A from h))]
    norm_num
  rw [if_neg h,zero (mem_image_of_mem p (show x ∈ Aᶜ from h))]
  norm_num

variable {L} {k : ℤ} (B : Gate L k)

def Gate.pair (z : Window) : ℂ := ⟨D.f z,min (D.g z) (B.b z)⟩

theorem Gate.continuous : Continuous B.pair := by
  have a : Continuous (fun z => (D.f z : ℂ) + (min (D.g z) (B.b z) : ℝ) * Complex.I) :=
    (Complex.continuous_ofReal.comp D.cf).add
      ((Complex.continuous_ofReal.comp (D.cg.min B.cont)).mul continuous_const)
  apply a.congr
  intro z
  exact Complex.re_add_im (B.pair z)

theorem Gate.joint_zero (z : Window) :
    B.pair z = 0 ↔ ∃ (e : D.f z = 0) (a : D.g z = 0), L.m ⟨⟨z,e⟩,a.ge⟩ = k := by
  constructor
  · intro h
    have e : D.f z = 0 := congrArg Complex.re h
    have i : min (D.g z) (B.b z) = 0 := congrArg Complex.im h
    have g : 0 ≤ D.g z := i.ge.trans (min_le_left _ _)
    have t : B.b z = if L.m ⟨⟨z,e⟩,g⟩ = k then 1 else -1 := B.sign ⟨⟨z,e⟩,g⟩
    rw [t] at i
    by_cases r : L.m ⟨⟨z,e⟩,g⟩ = k
    · rw [if_pos r] at i
      have a : D.g z = 0 := le_antisymm (by
        by_contra! p
        exact (lt_min p (by norm_num : (0:ℝ) < 1)).ne' i) g
      exact ⟨e,a,r⟩
    rw [if_neg r] at i
    linarith [min_le_right (D.g z) (-1)]
  rintro ⟨e,a,r⟩
  refine Complex.ext e ?_
  change min (D.g z) (B.b z) = 0
  have t : B.b z = if L.m ⟨⟨z,e⟩,a.ge⟩ = k then 1 else -1 := B.sign ⟨⟨z,e⟩,a.ge⟩
  rw [t,if_pos r,a]
  norm_num

variable (L)
def layer (k : ℤ) (nk : k ≠ 0) : Label D where
  m x := if L.m x = k then 1 else 0
  cm := (continuous_of_discreteTopology
    (f := fun j : ℤ => if j = k then (1:ℤ) else 0)).comp L.cm
  walls x h := if_neg (by rw [L.walls x h]; exact Ne.symm nk)
  rim x h e := if_neg (by rw [L.rim x h e]; exact Ne.symm nk)

variable {L}

theorem Gate.circulation_eq (nk : k ≠ 0) :
    circulation B.pair = 2 * π * ((layer L k nk).index : ℝ) := by
  have wall (x : I) (hx : x = 0 ∨ x = 1) (t : I) (e : D.f (x,t) = 0) :
      (B.pair (x,t)).im < 0 := by
    change min (D.g (x,t)) (B.b (x,t)) < 0
    by_cases a : 0 ≤ D.g (x,t)
    · let y : Kept D := ⟨⟨(x,t),e⟩,a⟩
      have b : B.b (x,t) = -1 :=
        (B.sign y).trans (if_neg (by rw [L.walls y hx]; exact Ne.symm nk))
      exact (min_le_right _ _).trans_lt (by rw [b]; norm_num)
    exact (min_le_left _ _).trans_lt (lt_of_not_ge a)
  have bot (t : I) (e : D.f (t,0) = 0) :
      (B.pair (t,0)).im < 0 :=
    (min_le_left _ _).trans_lt (D.bottom ⟨(t,0),e⟩ rfl)
  have nz (t : I) : B.pair (low t) ≠ 0 := by
    intro h
    obtain ⟨e,a,r⟩ := (B.joint_zero _).mp h
    exact nk (r.symm.trans (L.rim _ rfl a))
  let T := (layer L k nk).rowTest
  obtain ⟨P,eq⟩ := T.lifts.realize T.cont T.cj
  have j (t : I) (e : D.f (low t) = 0) :
      P.jump ⟨t,e⟩ = if 0 < (B.pair (low t)).im then 1 else 0 := by
    rw [eq]
    change (layer L k nk).read ⟨low t,e⟩ =
      if 0 < min (D.g (low t)) (B.b (low t)) then 1 else 0
    by_cases a : 0 ≤ D.g (low t)
    · let y : Kept D := ⟨⟨low t,e⟩,a⟩
      have b : B.b (low t) = if L.m y = k then 1 else -1 := B.sign y
      rw [Label.read,dif_pos a,b]
      change (if L.m y = k then 1 else (0 : ℤ)) = _
      by_cases m : L.m y = k
      · have p : 0 < D.g (low t) :=
          lt_of_le_of_ne a fun h => nk (m.symm.trans (L.rim y rfl h.symm))
        simp [m,lt_min_iff,p]
      norm_num [m,lt_min_iff]
    rw [Label.read,dif_neg a,if_neg (fun p => a ((lt_min_iff.mp p).1.le))]
  have top := edge_change (fun t => B.pair (low t)) (B.continuous.comp low_cont) nz P j
  have tot : (layer L k nk).index = P.index 0 1 := T.total P eq
  rw [← tot] at top
  have c := B.continuous
  unfold circulation
  rw [safe_edge (fun t => B.pair (1,t)) (c.comp (continuous_const.prodMk continuous_id)) (wall 1 (.inr rfl)),
    safe_edge (fun t => B.pair (0,t)) (c.comp (continuous_const.prodMk continuous_id)) (wall 0 (.inl rfl)),
    safe_edge (fun t => B.pair (t,0)) (c.comp (continuous_id.prodMk continuous_const)) bot]
  unfold low at top
  rw [top]
  ring


/-- Restriction to finitely many integer multiplicities. -/
def part (L : Label D) (s : Finset ℤ) : Label D where
  m x := if L.m x ∈ s then L.m x else 0
  cm := (continuous_of_discreteTopology
    (f := fun j : ℤ => if j ∈ s then j else 0)).comp L.cm
  walls x h := by simp [L.walls x h]
  rim x h e := by simp [L.rim x h e]

theorem index_scale (A C : Label D) (k : ℤ) (h : ∀ z, C.m z = k * A.m z) :
    C.index = k * A.index := by
  obtain ⟨P,e⟩ := A.rowTest.lifts.realize A.rowTest.cont A.rowTest.cj
  let R : Potential (D.f ∘ low) :=
    ⟨fun t => k * P.neg t,fun t => k * P.pos t,
      continuousOn_const.mul P.cn,continuousOn_const.mul P.cp⟩
  have eq (z : Zeros (D.f ∘ low)) : R.jump z = C.rowTest.j z := by
    have a : R.jump z = k * P.jump z := by simp only [Potential.jump,R,mul_sub]
    rw [a,e]
    change k * A.read (Label.top D z) = C.read (Label.top D z)
    unfold Label.read
    split <;> simp [h]
  unfold Label.index
  rw [C.rowTest.total R eq,A.rowTest.total P e]
  change R.index 0 1 = k * P.index 0 1
  simp only [Potential.index,Potential.value,R,mul_sub]
  split <;> split <;> rfl

theorem Gate.singleton (nk : k ≠ 0) :
    (k : ℝ) * circulation B.pair = 2 * π * ((part L {k}).index : ℝ) := by
  have e : (part L {k}).index = k * (layer L k nk).index := by
    apply index_scale
    intro z
    by_cases h : L.m z = k <;> simp [part,layer,h]
  rw [B.circulation_eq nk,e,Int.cast_mul]
  ring

theorem part_sum (L : Label D) (s : Finset ℤ) :
    (part L s).index = ∑ k ∈ s, (part L {k}).index := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    apply Label.index_zero
    intro z _
    simp [part]
  | @insert k s ks ih =>
    rw [Finset.sum_insert ks,← ih]
    apply Label.index_add
    intro z
    by_cases h : L.m z = k
    · simp [part,h,ks]
    simp [part,h]

/-- No isolated roots are needed. The sum is over nonzero signed
fiber masses, and each gate is arbitrary away from the retained base. -/
theorem weighted_winding (L : Label D) (B : ∀ k, Gate L k) :
    ∃ s : Finset ℤ, 0 ∉ s ∧ (∀ z : Kept D, L.m z ≠ 0 → L.m z ∈ s) ∧
      ∑ k ∈ s, (k : ℝ) * circulation (B k).pair = 2 * π * (L.index : ℝ) := by
  haveI : CompactSpace (Zeros D.f) :=
    isCompact_iff_compactSpace.mp (isClosed_eq D.cf continuous_const).isCompact
  haveI : CompactSpace (Kept D) :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const
      (D.cg.comp continuous_subtype_val)).isCompact
  have fin := (isCompact_range L.cm).finite inferInstance
  let s := fin.toFinset.erase 0
  have nz : 0 ∉ s := Finset.notMem_erase _ _
  have all (z : Kept D) (h : L.m z ≠ 0) : L.m z ∈ s :=
    Finset.mem_erase.mpr ⟨h,fin.mem_toFinset.mpr (mem_range_self z)⟩
  have eq : L.index = (part L s).index := by
    apply Label.index_congr
    intro z _
    by_cases h : L.m z = 0
    · simp [part,h]
    simp [part,all z h]
  refine ⟨s,nz,all,?_⟩
  rw [eq,part_sum,Int.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact (B k).singleton (by rintro rfl; exact nz hk)

end SquarePeg.PhysicalWinding
