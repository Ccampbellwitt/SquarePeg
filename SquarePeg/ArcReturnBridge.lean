import SquarePeg.ArcReturnWidth
/-! A compact set realizing every continuous positive weighting
contains a continuum from one residual axis to the other. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
variable {X : Type*} [MetricSpace X]

def AxisBridge (K : Set X) (f g : X → ℝ) :=
  ∃ C : Set X, IsCompact C ∧ IsConnected C ∧ C ⊆ K ∧
    (∃ x ∈ C, f x = 0) ∧ (∃ x ∈ C, g x = 0)

theorem clopen_sides [CompactSpace X] {A B : Set X} (ca : IsClosed A) (cb : IsClosed B)
    (sep : ∀ x ∈ A, ∀ y ∈ connectedComponent x, y ∉ B) :
    ∃ U : Set X, IsClopen U ∧ A ⊆ U ∧ U ⊆ Bᶜ := by
  let P := fun S : Set X => ∃ U : Set X, IsClopen U ∧ S ⊆ U ∧ U ⊆ Bᶜ
  apply ca.isCompact.induction_on (p := P)
  · exact ⟨∅,isClopen_empty,Subset.rfl,empty_subset _⟩
  · rintro S T st ⟨U,c,h,d⟩
    exact ⟨U,c,st.trans h,d⟩
  · rintro S T ⟨U,c,h,d⟩ ⟨V,e,k,f⟩
    exact ⟨U ∪ V,c.union e,union_subset_union h k,union_subset d f⟩
  intro x hx
  obtain ⟨U,c,a,s⟩ := RelativePhase.clopen_neighborhood (x := x)
    cb.isOpen_compl (fun y hy => sep x hx y hy)
  exact ⟨U,mem_nhdsWithin_of_mem_nhds (c.2.mem_nhds a),U,c,Subset.rfl,s⟩

theorem axis_bridge {K : Set X} (ck : IsCompact K) {f g : X → ℝ}
    (cf : Continuous f) (cg : Continuous g)
    (pos : ∀ x ∈ K, 0 ≤ f x ∧ 0 ≤ g x)
    (hit : ∀ l : X → ℝ, Continuous l → ∃ x ∈ K, exp (l x) * f x = g x) :
    AxisBridge K f g := by
  classical
  letI : CompactSpace ↥K := isCompact_iff_compactSpace.mp ck
  let F := fun x : K => f x.val
  let G := fun x : K => g x.val
  have u : Continuous F := cf.comp continuous_subtype_val
  have v : Continuous G := cg.comp continuous_subtype_val
  by_contra bad
  have sep : ∀ x ∈ {x : K | G x = 0}, ∀ y ∈ connectedComponent x,
      y ∉ {x : K | F x = 0} := by
    intro x hx y hy fy
    apply bad
    exact ⟨Subtype.val '' connectedComponent x,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      fun _ h => by obtain ⟨a,_,rfl⟩ := h; exact a.property,
      ⟨_,⟨y,hy,rfl⟩,fy⟩,⟨_,⟨x,mem_connectedComponent,rfl⟩,hx⟩⟩
  obtain ⟨U,cu,a,d⟩ := clopen_sides (isClosed_eq v continuous_const)
    (isClosed_eq u continuous_const) sep
  let T := fun x : K => if x ∈ U then (1:ℝ) else 0
  have ct : Continuous T := by
    apply Continuous.if _ continuous_const continuous_const
    intro x hx
    change x ∈ frontier U at hx
    rw [frontier,cu.1.closure_eq,cu.2.interior_eq] at hx
    exact (hx.2 hx.1).elim
  have num (x : K) : 0 < G x + T x := by
    have gp : 0 ≤ G x := (pos _ x.property).2
    by_cases m : x ∈ U
    · simp only [T,if_pos m]; linarith
    have n : G x ≠ 0 := fun e => m (a e)
    simpa [T,m] using lt_of_le_of_ne gp n.symm
  have den (x : K) : 0 < F x + (1 - T x) := by
    have fp : 0 ≤ F x := (pos _ x.property).1
    by_cases m : x ∈ U
    · have n : F x ≠ 0 := d m
      simpa [T,m] using lt_of_le_of_ne fp n.symm
    simp only [T,if_neg m]; linarith
  let R := fun x : K => (G x + T x) / (F x + (1 - T x))
  have cr : Continuous R := (v.add ct).div (u.add (continuous_const.sub ct)) (fun x => (den x).ne')
  have rp (x : K) : 0 < R x := div_pos (num x) (den x)
  obtain ⟨l,hl⟩ := ContinuousMap.exists_restrict_eq ck.isClosed
    (⟨_,cr.log (fun x => (rp x).ne')⟩ : C(↥K,ℝ))
  obtain ⟨x,hx,eq⟩ := hit l l.continuous
  let y : K := ⟨x,hx⟩
  have ey : l x = log (R y) := DFunLike.congr_fun hl y
  rw [ey,exp_log (rp y)] at eq
  change R y * F y = G y at eq
  have id : R y * (F y + (1 - T y)) = G y + T y :=
    div_mul_cancel₀ _ (den y).ne'
  have e : T y = 1 ∨ T y = 0 := by unfold T; split <;> simp
  rcases e with e|e <;> rw [e] at id <;> nlinarith [rp y]
end SquarePeg.ArcReturn
