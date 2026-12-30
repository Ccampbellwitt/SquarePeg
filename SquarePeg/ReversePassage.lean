import SquarePeg.PhysicalWinding
import SquarePeg.DiagonalFibers

/-! A four-edge winding detects the signed mass of just the middle order.
Use the first coordinate from B = Z to C = Z, and the second from the
carrier to the probe. The chart construction is a geometric input. -/
noncomputable section
namespace SquarePeg.ReversePassage
open Set Real LocalDegree TurningSectors DiagonalFibers PhysicalWinding DiagonalMeans
open scoped unitInterval

variable {f : I × I → ℝ} {M : Set (Zeros f)}

/-- The upper ray detects precisely the selected zeros on the left edge.
The other three edges may contain arbitrary zeros of the real part. -/
theorem middle_index (cf : Continuous f) (cl : IsClopen M)
    (p : I × I → ℂ) (cp : Continuous p) (re : ∀ x, (p x).re = f x)
    (pos : ∀ t, ∀ h : f (0,t) = 0, 0 < (p (0,t)).im ↔ (⟨(0,t),h⟩ : Zeros f) ∈ M)
    (nz : ∀ t, p (0,t) ≠ 0)
    (right : ∀ t, (p (1,t)).re = 0 → (p (1,t)).im < 0)
    (bot : ∀ t, (p (t,0)).re = 0 → (p (t,0)).im < 0)
    (top : ∀ t, (p (t,1)).re = 0 → (p (t,1)).im < 0) :
    circulation p = 2 * π * (mass cf 0 M : ℝ) := by
  let T := test cf (cl.continuous_indicator (one_cont f)) (fiber_cont 0)
  obtain ⟨P,eq⟩ := T.lifts.realize T.cont T.cj
  have jump (t : I) (h : f (0,t) = 0) :
      P.jump ⟨t,h⟩ = if 0 < (p (0,t)).im then 1 else 0 := by
    rw [eq]
    let z : Zeros f := ⟨(0,t),h⟩
    change M.indicator (one f) z = _
    by_cases m : z ∈ M
    · rw [indicator_of_mem m,if_pos ((pos t h).mpr m)]
      rfl
    rw [indicator_of_notMem m,if_neg (fun h' => m ((pos t h).mp h'))]
  have tot : mass cf 0 M = P.index 0 1 :=
    (mass_eq cf 0 cl).trans (T.total P eq)
  have edge :
      Mirror.change (fun t => p (0,t)) = branch (p (0,1)) - branch (p (0,0)) -
        2 * π * (P.index 0 1 : ℝ) := by
    let q (x : I × I) : ℂ := ⟨f x,(p x).im⟩
    have same : q = p := funext fun x => Complex.ext (re x).symm rfl
    have cq : Continuous q := same.symm ▸ cp
    have nq : ∀ t, q (0,t) ≠ 0 := by rw [same]; exact nz
    have rule := edge_change (fun t => q (0,t))
      (cq.comp (continuous_const.prodMk continuous_id)) nq P jump
    rw [same] at rule
    exact rule
  unfold circulation
  rw [safe_edge (fun t => p (1,t)) (cp.comp (continuous_const.prodMk continuous_id)) right,
    safe_edge (fun t => p (t,0)) (cp.comp (continuous_id.prodMk continuous_const)) bot,
    safe_edge (fun t => p (t,1)) (cp.comp (continuous_id.prodMk continuous_const)) top,
    edge,tot]
  ring

/-- Only the selected order must avoid the horizontal edges. A single
component of the exact zero set crosses every vertical fiber. -/
theorem selected_crossing (cf : Continuous f) (cl : IsClopen M)
    (ends : ∀ z ∈ M, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (nz : mass cf 0 M ≠ 0) :
    ∃ S ⊆ M, IsCompact S ∧ IsConnected S ∧ (fun z : Zeros f => z.val.1) '' S = univ := by
  haveI : CompactSpace (Zeros f) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cf continuous_const).isCompact
  let d : Weight (Zeros f) ℤ :=
    ⟨mass cf 0, by unfold mass; rw [preimage_empty]; exact Weight.empty _, mass_add cf 0⟩
  obtain ⟨x,hx,hs⟩ := d.supported_piece cl nz
  refine ⟨connectedComponent x,cl.connectedComponent_subset hx,
    isClosed_connectedComponent.isCompact,isConnected_connectedComponent,
    eq_univ_of_forall fun b => ?_⟩
  let F := {z : Zeros f | z.val.1 = b}
  have cF : IsClosed F :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  by_contra miss
  obtain ⟨U,cu,xu,sub⟩ := RelativePhase.clopen_neighborhood (x := x)
    cF.isOpen_compl (fun y hy eq => miss ⟨y,hy,eq⟩)
  obtain ⟨V,cv,inc,ne⟩ := hs _ (cu.inter cl) ⟨xu,hx⟩
  have none : includeRoot f b ⁻¹' V = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    exact sub (inc hz).1 (show includeRoot f b z ∈ F from rfl)
  apply ne
  change mass cf 0 V = 0
  rw [transport cf cv (fun z hz => ends z (inc hz).2) 0 b]
  unfold mass
  rw [none]
  exact Weight.empty _

/-- With a positive-to-negative scalar crossing and zero middle mass,
one connected crossing stays entirely outside the middle order. -/
theorem outside_crossing (cf : Continuous f) (cl : IsClopen M)
    (bot : ∀ b, 0 < f (b,0)) (top : ∀ b, f (b,1) < 0)
    (zero : mass cf 0 M = 0) :
    ∃ S ⊆ Mᶜ, IsCompact S ∧ IsConnected S ∧
      (fun z : Zeros f => z.val.1) '' S = univ := by
  have total : mass cf 0 univ = -1 := by
    unfold mass
    rw [preimage_univ]
    change degree cf (one_cont f) (fiber_cont 0) = -1
    rw [degree_constant cf (one_cont f) (fiber_cont 0) 1 (fun _ _ => rfl)]
    rw [if_pos (show f (fiber 0 1) ≤ 0 from (top 0).le),
      if_neg (show ¬ f (fiber 0 0) ≤ 0 from not_le.mpr (bot 0))]
    norm_num
  have add := mass_add cf 0 M Mᶜ cl cl.compl disjoint_compl_right
  rw [union_compl_self,total,zero,zero_add] at add
  refine selected_crossing cf cl.compl ?_ (by rw [← add]; decide)
  rintro ⟨⟨b,t⟩,h⟩ _
  change t ≠ 0 ∧ t ≠ 1
  constructor
  · rintro rfl
    exact (bot b).ne' h
  · rintro rfl
    exact (top b).ne h

/-- The two ends of a selected order have opposite signs of the
third parameter relative to the observer. -/
theorem third_visit {S : Set (Zeros f)} (cs : IsConnected S)
    (cover : (fun z : Zeros f => z.val.1) '' S = univ)
    (a : Zeros f → ℝ) (ca : ContinuousOn a S)
    (left : ∀ z ∈ S, z.val.1 = 0 → 0 < a z)
    (right : ∀ z ∈ S, z.val.1 = 1 → a z < 0) :
    ∃ z ∈ S, a z = 0 := by
  obtain ⟨x,hx,ex⟩ := (show (0 : I) ∈ (fun z : Zeros f => z.val.1) '' S by
    rw [cover]; exact mem_univ _)
  obtain ⟨y,hy,ey⟩ := (show (1 : I) ∈ (fun z : Zeros f => z.val.1) '' S by
    rw [cover]; exact mem_univ _)
  exact cs.isPreconnected.intermediate_value hy hx ca
    (show (0:ℝ) ∈ Icc (a y) (a x) from ⟨(right y hy ey).le,(left x hx ex).le⟩)

/-- Three visits on a single reverse component calibrate the turns. -/
theorem reverse_turns {d u v k m n : ℤ}
    (a : d = 270 + 360*k) (b : u = -45 + 360*m) (c : v = -45 + 360*n)
    (sum : d + u + v = 180) (atA : 0 < d) (atB : -360 < u) (atC : -360 < v) :
    d = 270 ∧ u = -45 ∧ v = -45 := by
  omega

/-- The late prediction has two possible integer labels after
the right-edge reading has been calibrated. -/
theorem later_turns {d u v m : ℤ}
    (b : u = -45 + 360*m) (c : v = 315)
    (sum : d + u + v = 180) (lo : -360 < u) (hi : u < 360) :
    (u = -45 ∧ d = -90) ∨ (u = 315 ∧ d = -450) := by
  omega

/-- Threshold an integer reading on the exterior and interior.
An upward change by one across the seam is counted precisely
when it starts from zero. -/
theorem threshold_jump {a b : ℤ} (same : a = b ∨ a = b + 1) :
    (if 1 ≤ a then (1:ℤ) else 0) - (if 1 ≤ b then (1:ℤ) else 0) =
      if a = b+1 ∧ b = 0 then 1 else 0 := by
  split_ifs <;> omega

/-- A potential calibrated on the right axis selects the given clopen
class even if its zeros include intervals or there are other classes. -/
theorem calibrated_crossing (cf : Continuous f) (cl : IsClopen M)
    (ends : ∀ z ∈ M, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (P : Potential (f ∘ fiber 1))
    (jump : ∀ z, P.jump z = M.indicator (one f) (includeRoot f 1 z))
    (start : P.value 0 = 0) (stop : P.value 1 = 1) :
    ∃ S ⊆ M, IsCompact S ∧ IsConnected S ∧ (fun z : Zeros f => z.val.1) '' S = univ := by
  have idx : mass cf 1 M = P.index 0 1 :=
    (mass_eq cf 1 cl).trans ((test cf (cl.continuous_indicator (one_cont f))
      (fiber_cont 1)).total P jump)
  apply selected_crossing cf cl ends
  rw [transport cf cl ends 0 1,idx,Potential.index,start,stop]
  decide

end SquarePeg.ReversePassage
end
