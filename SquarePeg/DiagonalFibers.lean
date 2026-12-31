import SquarePeg.TurningSectors

/-! Signed transport of an additional mark over a prescribed compact
connected family. The result gives a connected lift, with no choice of a
single zero in each fiber. -/
noncomputable section
namespace SquarePeg.DiagonalFibers
open Set LocalDegree TurningSectors
open scoped unitInterval

variable {B : Type*} [MetricSpace B] {f : B × I → ℝ}

def includeRoot (f : B × I → ℝ) (b : B) (z : Zeros (f ∘ fiber b)) :
    Zeros f := ⟨(b,z.val),z.property⟩

theorem include_cont (b : B) : Continuous (includeRoot f b) :=
  ((fiber_cont b).comp continuous_subtype_val).subtype_mk _

def one (f : B × I → ℝ) (_ : Zeros f) : ℤ := 1

theorem one_cont (f : B × I → ℝ) : Continuous (one f) := continuous_const

/-- The signed index in a single fiber, restricted to a set of joint zeros. -/
def mass (cf : Continuous f) (b : B) (U : Set (Zeros f)) : ℤ :=
  (test cf (one_cont f) (fiber_cont b)).weight.val (includeRoot f b ⁻¹' U)

/-- Restriction to a clopen selection agrees with using its indicator
as the integer jump before taking the fiber degree. -/
theorem mass_eq (cf : Continuous f) (b : B) {U : Set (Zeros f)} (cl : IsClopen U) :
    mass cf b U = degree cf (cl.continuous_indicator (one_cont f)) (fiber_cont b) := by
  let t := test cf (one_cont f) (fiber_cont b)
  let V := includeRoot f b ⁻¹' U
  have cv : IsClopen V := cl.preimage (include_cont b)
  refine (t.evaluate cv _ (t.prescribed V cv)).trans ?_
  let u := test cf (cl.continuous_indicator (one_cont f)) (fiber_cont b)
  refine (u.total (t.piece V cv) ?_).symm
  intro z
  rw [t.prescribed]
  change V.indicator t.j z = U.indicator (one f) (includeRoot f b z)
  by_cases hz : includeRoot f b z ∈ U
  · rw [indicator_of_mem (show z ∈ V from hz),indicator_of_mem hz]
    rfl
  rw [indicator_of_notMem (show z ∉ V from hz),indicator_of_notMem hz]

theorem mass_add (cf : Continuous f) (b : B) (U V : Set (Zeros f))
    (hu : IsClopen U) (hv : IsClopen V) (d : Disjoint U V) :
    mass cf b (U ∪ V) = mass cf b U + mass cf b V := by
  unfold mass
  rw [preimage_union]
  exact Weight.add _ _ _ (hu.preimage (include_cont b)) (hv.preimage (include_cont b))
    (disjoint_left.mpr fun _ x y => disjoint_left.mp d x y)

/-- Signed mass is preserved on the given base, including in the
presence of folds or intervals of marked roots. -/
theorem transport [PreconnectedSpace B] (cf : Continuous f)
    {U : Set (Zeros f)} (cl : IsClopen U)
    (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1) (a b : B) :
    mass cf a U = mass cf b U := by
  rw [mass_eq cf a cl,mass_eq cf b cl]
  exact isPreconnected_univ.constant (marked_degree cf cl ends).continuousOn
    (mem_univ a) (mem_univ b)

/-- Opposite endpoint signs give an actual connected set of joint roots
projecting onto the entire specified base. The direction here is the
decreasing test for the second diagonal mark. -/
theorem connected_lift [CompactSpace B] [PreconnectedSpace B] (a : B)
    (cf : Continuous f) (left : ∀ b, 0 < f (b,0)) (right : ∀ b, f (b,1) < 0) :
    ∃ S : Set (Zeros f), IsCompact S ∧ IsConnected S ∧
      (fun z : Zeros f => z.val.1) '' S = univ := by
  haveI : CompactSpace (Zeros f) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cf continuous_const).isCompact
  have total : mass cf a univ = -1 := by
    unfold mass
    rw [preimage_univ]
    change degree cf (one_cont f) (fiber_cont a) = -1
    rw [degree_constant cf (one_cont f) (fiber_cont a) 1 (fun _ _ => rfl)]
    rw [if_pos (show f (fiber a 1) ≤ 0 from (right a).le),
      if_neg (show ¬ f (fiber a 0) ≤ 0 from not_le.mpr (left a))]
    norm_num
  have empty (b : B) : mass cf b ∅ = 0 := by
    unfold mass
    rw [preimage_empty]
    exact Weight.empty _
  refine full_projection (mass cf a) (fun z => z.val.1) (continuous_fst.comp continuous_subtype_val)
    (empty a) (by rw [total]; decide) (mass_add cf a) ?_
  intro V cv b miss
  have ends (z : Zeros f) (_ : z ∈ V) : z.val.2 ≠ 0 ∧ z.val.2 ≠ 1 := by
    rcases z with ⟨⟨y,t⟩,h⟩
    change t ≠ 0 ∧ t ≠ 1
    constructor
    · rintro rfl
      exact (left y).ne' h
    · rintro rfl
      exact (right y).ne h
  rw [transport cf cv ends a b]
  have e : includeRoot f b ⁻¹' V = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun z hz => miss ⟨includeRoot f b z,hz,rfl⟩
  unfold mass
  rw [e]
  exact Weight.empty _

/-- With turns measured in degrees the test at the ends of AB has
values 360 and 90 - δ. Every selected zero should realize turn 180. -/
theorem second_mark [CompactSpace B] [PreconnectedSpace B] (a : B)
    {g : B × I → ℝ} (cg : Continuous g)
    (atA : ∀ b, g (b,0) = 360) (atB : ∀ b, g (b,1) ≤ 90) :
    ∃ S : Set (Zeros (fun p => g p - 180)), IsCompact S ∧ IsConnected S ∧
      (fun z : Zeros (fun p => g p - 180) => z.val.1) '' S = univ := by
  refine connected_lift a (f := fun p => g p - 180) (cg.sub continuous_const) ?_ ?_
  · intro b
    change 0 < g (b,0) - 180
    linarith [atA b]
  intro b
  change g (b,1) - 180 < 0
  linarith [atB b]

/-- A residue in the inner 90 degrees and a measured turn strictly
between -315 and 315 degrees have no room for a full turn correction. -/
theorem choose_turn {d r : ℝ} {k : ℤ}
    (a : -45 ≤ r) (b : r ≤ 45) (lo : -315 < d) (hi : d < 315)
    (eq : d = r + 360*(k:ℝ)) : d = r := by
  rcases lt_trichotomy k 0 with neg | zero | pos
  · have h : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  · simp [zero] at eq
    exact eq
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith

/-- The readings at the three observers put the endpoint signs on the
second mark and determine the angular position of the first. -/
theorem diagonal_readings {ab ax aq cb cx ca bx ba bq δ : ℝ}
    (atA : ab - aq = 315) (toX : ax - ab = 45)
    (atC : cb - ca = 45) (arc : cx - cb = δ - 45)
    (atB : ba - bq = 90) (fromX : bx - ba = -δ) :
    ax - aq = 360 ∧ cx - ca = δ ∧ bx - bq = 90 - δ := by
  refine ⟨?_,?_,?_⟩ <;> linarith

/-- Measured about C, A and B are later while X is earlier.
The inequalities are stable for a positive angular error e. -/
theorem squeeze {a b q x δ e : ℝ}
    (late : b ≤ e) (early : 45-e ≤ x) (domain : -315-e ≤ q)
    (ab : b - a = 45) (bq : b - q = 315)
    (ax : x - a = δ) (bound : δ ≤ 90) :
    -e ≤ b ∧ -45-e ≤ a ∧ a ≤ -45+e ∧ q ≤ -315+e ∧
      90-2*e ≤ δ ∧ x ≤ 45+e := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- When B and X are both earlier than C and A is later, the first
diagonal mark reaches at least the midpoint in the angular limit. -/
theorem midpoint_bound {a b x δ e : ℝ}
    (late : a ≤ e) (early : 45-e ≤ x) (before : 45-e ≤ b)
    (ab : b - a = 45) (ax : x - a = δ) :
    -e ≤ a ∧ b ≤ 45+e ∧ 45-2*e ≤ δ := by
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem opposite_turns {a b q y : ℝ}
    (aq : a - q = 270) (bq : b - q = 315) (below : y < q) :
    y-a < -270 ∧ 315 < b-y := by
  constructor <;> linarith

/-- At A, the later readings of B and Y lie on a branch shorter than
one turn. Even the next representative above Q is forbidden for Y. -/
theorem later_choice {b y q l e : ℝ} {n : ℤ}
    (gap : 2*e < l) (bq : b-q = 315) (base : l-360-e < q)
    (low : l-360-e < y) (high : y < e) (last : b < e)
    (residue : y = q+360*(n:ℝ)) : b-y = 315 := by
  rcases lt_trichotomy n 0 with neg | zero | pos
  · have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  · rw [zero,Int.cast_zero] at residue
    linarith
  have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  linarith

/-- At B the earlier readings of Y and A prevent a negative extra turn. -/
theorem earlier_choice {a y η : ℝ} {n : ℤ} (width : a-y < 360)
    (angle : 0 < η) (residue : y-a = -η+360*(n:ℝ)) : 0 ≤ n := by
  by_contra! bad
  have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  linarith

/-- The three readings can be taken at three different configurations.
The two integer offsets and the A turn have already been transported. -/
theorem forbidden_order {u v w η : ℝ} {n : ℤ}
    (atA : u = 315) (atB : v = -η+360*(n:ℝ)) (sign : 0 ≤ n)
    (acute : η < 90) (sum : u+v+w = 180) (atY : 0 ≤ w) : False := by
  have h : (0:ℝ) ≤ n := by exact_mod_cast sign
  linarith

/-- The repeated move from C to A at a fixed B observer contradicts
any upper bound for its local argument lift. -/
theorem no_repeated_step {S : Set ℝ} {u : ℝ} (ne : S.Nonempty)
    (bound : ∀ t ∈ S, t ≤ u) (step : ∀ t ∈ S, t+45 ∈ S) : False := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨n,hn⟩ := exists_nat_gt ((u-x)/45)
  have mem (k : ℕ) : x + (k:ℝ)*45 ∈ S := by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact step _ ih
  linarith [bound _ (mem n)]

/-- In the remaining order an angular gap forces an angular lower
bound on the first diagonal mark, and a later mark on the other sheet. -/
theorem later_diagonal {a b x y δ η l e : ℝ} {n : ℤ}
    (width : 2*e < l) (late : a ≤ e) (early : l-e ≤ x)
    (ab : b-a = 45) (ax : x-a = δ)
    (yy : y ≤ e) (angle : δ < η) (acute : η < 90)
    (residue : y-a = η+360*(n:ℝ)) :
    l-2*e ≤ δ ∧ y-a < -270 ∧ 315 < b-y := by
  have neg : n < 0 := by
    by_contra! h
    have h0 : (0:ℝ) ≤ n := by exact_mod_cast h
    linarith
  have h : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
  refine ⟨?_,?_,?_⟩ <;> linarith

end SquarePeg.DiagonalFibers
