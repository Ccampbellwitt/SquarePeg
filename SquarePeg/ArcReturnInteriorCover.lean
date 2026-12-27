import SquarePeg.ArcReturn

/-! Prescribe interior targets without giving up either mark.
The resulting compact connected family stays at positive physical scale. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}
variable {M : Type*} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
variable {point : M → ℂ}

omit [ConnectedSpace M] in
theorem uniform_ends (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (cm : Continuous point)
    (ip : ∀ x, 0 < ρ (point x)) :
    ∃ l r : ℝ, 0 < l ∧ l ≤ 1/2 ∧ 1/2 ≤ r ∧ r < 1 ∧
      ∀ x z, turn γ z (point x) l < π ∧ π < turn γ z (point x) r := by
  let F := fun p : (M × Circle) × I => turn γ p.1.2 (point p.1.1) p.2.val
  have cf : Continuous F := turn_c c (continuous_snd.comp continuous_fst)
    (cm.comp (continuous_fst.comp continuous_fst)) (continuous_subtype_val.comp continuous_snd)
    (fun p e => (ip p.1.1).ne' ((bd _).mpr e))
  obtain ⟨δ,dp,small⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous cf) Real.pi Real.pi_pos
  let a := min (δ/2) (1/2)
  have ap : 0 < a := lt_min (by linarith) (by norm_num)
  have ah : a ≤ 1/2 := min_le_right _ _
  have ad : a < δ := (min_le_left _ _).trans_lt (by linarith)
  let l : I := ⟨a,ap.le,by linarith⟩
  let r : I := ⟨1-a,by linarith,by linarith⟩
  refine ⟨a,1-a,ap,ah,by linarith,by linarith,?_⟩
  intro x z
  have l0 : dist ((x,z),l) ((x,z),(0:I)) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨dp,by rw [Subtype.dist_eq,Real.dist_eq,show l.val = a from rfl,
      show (0:I).val = 0 from rfl,sub_zero,abs_of_pos ap]; exact ad⟩
  have r1 : dist ((x,z),(1:I)) ((x,z),r) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨dp,by rw [Subtype.dist_eq,Real.dist_eq,show r.val = 1-a from rfl,
      show (1:I).val = 1 from rfl,sub_sub_cancel,abs_of_pos ap]; exact ad⟩
  have hl := (abs_lt.mp (show |F ((x,z),l) - F ((x,z),0)| < π by
    rw [← Real.dist_eq]; exact small l0)).2
  have hr := (abs_lt.mp (show |F ((x,z),1) - F ((x,z),r)| < π by
    rw [← Real.dist_eq]; exact small r1)).2
  have zero : F ((x,z),0) = 0 := by simp [F,turn,Mirror.change_const]
  have one : F ((x,z),1) = 2*π := pos _ (ip x) z
  change F ((x,z),l) < π ∧ π < F ((x,z),r)
  constructor <;> linarith

def Crosses (U V Z : ℂ) : Prop :=
  (∃ q : ℝ, 1 < q ∧ V = U + (q:ℂ)*(Z-U)) ∧ ‖V-U‖ = ‖Z-U‖ + ‖V-Z‖

theorem crosses_of_turn {z : Circle} {h : ℝ} {Z : ℂ} (c : Continuous γ)
    (ne : Z ∉ range γ) (hit : turn γ z Z h = π) :
    Crosses (γ z) (γ (rot z h)) Z := by
  have e := turn_exp (z := z) c ne h
  rw [hit] at e
  obtain ⟨q,hq,v⟩ := beyond (fun eq => ne ⟨z,eq.symm⟩)
    (fun eq => ne ⟨rot z h,eq.symm⟩) e.symm
  refine ⟨⟨q,hq,v⟩,?_⟩
  have w : γ (rot z h) - Z = ((q-1:ℝ):ℂ)*(Z-γ z) := by
    rw [v,Complex.ofReal_sub,Complex.ofReal_one]; ring
  rw [w,v,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (by linarith : 0 ≤ q), Real.norm_of_nonneg (by linarith : 0 ≤ q-1)]
  ring

theorem protected_cover (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (cm : Continuous point) (ip : ∀ x, 0 < ρ (point x)) :
    ∃ dir : Bool, ∃ K : Set (M × ((ℝ × Circle) × I × I)), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, p.2.1.1 ∈ Ioo (0:ℝ) 1 ∧
        Returns γ ρ dir p.2.1.1 p.2.1.2 p.2.2 ∧
        Crosses (γ p.2.1.2) (γ (rot p.2.1.2 p.2.1.1)) (point p.1)) ∧
      ∀ x, ∃ y, (x,y) ∈ K := by
  obtain ⟨l,r,lp,lh,rh,rp,ends⟩ := uniform_ends c pos bd cm ip
  have lr := lh.trans rh
  haveI : ConnectedSpace (Icc l r) := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  have m : Icc l r ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo lp rp
  have nz (t : Icc l r) (w : Circle) :
      residual ρ (γ w) (γ (rot w t.val)) ≠ 0 := fun e =>
    miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne w (m t.property))) e)
  let a : Icc l r := ⟨1/2,lh,rh⟩
  obtain ⟨dir,S,cs,con,hits,onto⟩ := side_sweep c cr pos bd Subtype.val
    continuous_subtype_val nz a wrap
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp con
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  obtain ⟨z,t,ht⟩ := onto ⟨l,le_rfl,lr⟩
  obtain ⟨w,u,hu⟩ := onto ⟨r,lr,le_rfl⟩
  let left : S := ⟨_,ht⟩
  let right : S := ⟨_,hu⟩
  let v : M × S → Circle := fun p => p.2.val.1.2
  let h : M × S → ℝ := fun p => p.2.val.1.1.val
  have cb : Continuous (fun p : M × S => p.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cv : Continuous v := continuous_snd.comp cb
  have ch : Continuous h := continuous_subtype_val.comp (continuous_fst.comp cb)
  have ne (x) : point x ∉ range γ := fun e => (ip x).ne' ((bd _).mpr e)
  let F := fun p : M × S => turn γ (v p) (point p.1) (h p) - π
  have cf : Continuous F :=
    (turn_c c cv (cm.comp continuous_fst) ch (fun p => ne p.1)).sub continuous_const
  obtain ⟨L,cl,cn,root,proj⟩ := Exchange.continuum_projection F cf left right
    (fun x => sub_neg.mpr (ends x z).1) (fun x => sub_pos.mpr (ends x w).2)
  let j := fun p : M × S => (p.1,(h p,v p),p.2.val.2)
  have cj : Continuous j := continuous_fst.prodMk ((ch.prodMk cv).prodMk
    (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))
  refine ⟨dir,j '' L,cl.image cj,cn.image _ cj.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨m p.2.val.1.1.property,hits _ p.2.property,
      crosses_of_turn c (ne p.1) (sub_eq_zero.mp (root _ hp))⟩
  intro x
  obtain ⟨y,hy⟩ := proj x
  exact ⟨_,_,hy,rfl⟩

theorem length_floor {U V Z : ℂ} {r : ℝ}
    (e : Crosses U V Z) (a : r ≤ ‖Z-U‖) (b : r ≤ ‖V-Z‖) : 2*r ≤ ‖V-U‖ := by
  linarith [e.2]

/-- The lower bound comes from the chosen interior targets.
It is simultaneous across the whole marked continuum. -/
theorem quantitative_cover (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (cm : Continuous point) (ip : ∀ x, 0 < ρ (point x))
    {r : ℝ} (hr : 0 < r) (far : ∀ x z, r ≤ ‖point x - γ z‖) :
    ∃ dir : Bool, ∃ K : Set (M × ((ℝ × Circle) × I × I)), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, Returns γ ρ dir p.2.1.1 p.2.1.2 p.2.2 ∧
        Crosses (γ p.2.1.2) (γ (rot p.2.1.2 p.2.1.1)) (point p.1) ∧
        0 < 2*r ∧ 2*r ≤ ‖γ (rot p.2.1.2 p.2.1.1) - γ p.2.1.2‖) ∧
      ∀ x, ∃ y, (x,y) ∈ K := by
  obtain ⟨dir,K,ck,cn,hits,onto⟩ := protected_cover c inj cr pos bd miss wrap cm ip
  refine ⟨dir,K,ck,cn,?_,onto⟩
  intro p hp
  obtain ⟨_,hit,cross⟩ := hits _ hp
  refine ⟨hit,cross,by positivity,length_floor cross (far _ _) ?_⟩
  rw [norm_sub_rev]
  exact far _ _

end SquarePeg.ArcReturn
