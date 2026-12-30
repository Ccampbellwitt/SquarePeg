import SquarePeg.JointSlice

/-! Gates on the original three-equation zero set. Only signs at
the physical joint zeros matter, even for an interval of markers. -/
noncomputable section
namespace SquarePeg.JointBoundary
open Set Filter Topology LocalDegree TurningSectors FoldTransport
  PhysicalSideIndex DiagonalFibers JointSlice
open scoped unitInterval

variable {D : Collar} {H : Kept D × I → ℝ}

def embed (x : Zeros H) : Window × I := (x.val.1.val.val,x.val.2)

theorem embed_cont : Continuous (embed (H := H)) := by unfold embed; fun_prop

theorem embed_inj : Function.Injective (embed (H := H)) := by
  intro x y e
  have base := congrArg (fun p : Window × I => p.1) e
  have mark := congrArg (fun p : Window × I => p.2) e
  exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext base)) mark)

def level (H : Kept D × I → ℝ) : Set (Zeros H) :=
  {x | D.g x.val.1.val.val = 0}

structure Gate (U : Set (Zeros H)) where
  b : Window × I → ℝ
  cb : Continuous b
  pos : ∀ x ∈ level H, x ∈ U → 0 < b (embed x)
  neg : ∀ x ∈ level H, x ∉ U → b (embed x) < 0


theorem exists_gate (ch : Continuous H) {U : Set (Zeros H)}
    (cl : IsClopen U) : Nonempty (Gate U) := by
  haveI : CompactSpace (Zeros D.f) :=
    isCompact_iff_compactSpace.mp (isClosed_eq D.cf continuous_const).isCompact
  haveI : CompactSpace (Kept D) :=
    isCompact_iff_compactSpace.mp (isClosed_le continuous_const
      (D.cg.comp continuous_subtype_val)).isCompact
  haveI : CompactSpace (Zeros H) :=
    isCompact_iff_compactSpace.mp (isClosed_eq ch continuous_const).isCompact
  have a := (cl.compl.isClosed.isCompact.image (embed_cont (H := H))).isClosed
  have b := (cl.isClosed.isCompact.image (embed_cont (H := H))).isClosed
  have d : Disjoint (embed '' Uᶜ) (embed '' U) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hx ((embed_inj e) ▸ hy)
  obtain ⟨u,z,o,_⟩ := exists_continuous_zero_one_of_isClosed a b d
  refine ⟨⟨fun x => 2 * u x - 1,(continuous_const.mul u.continuous).sub continuous_const,?_,?_⟩⟩
  · intro x _ hx
    change 0 < 2 * u (embed x) - 1
    rw [o (mem_image_of_mem _ hx)]
    norm_num
  intro x _ hx
  change 2 * u (embed x) - 1 < 0
  rw [z (mem_image_of_mem _ (show x ∈ Uᶜ from hx))]
  norm_num


/-- Compute the true fiber mass on the exact level by sampling the
extended determinant on any sufficiently close, possibly off-level line. -/
theorem gate_column (ch : Continuous H) {U : Set (Zeros H)}
    (cl : IsClopen U) (ends : ∀ x ∈ U, x.val.2 ≠ 0 ∧ x.val.2 ≠ 1)
    (B : Gate U) {h : Window × I → ℝ} (c : Continuous h)
    (same : ∀ z : Kept D, ∀ t, h (z.val.val,t) = H (z,t))
    (z : Kept D) (hz : D.g z.val.val = 0) :
    ∃ ε > (0:ℝ), ∀ x : Window, dist x z.val.val < ε → ∀ n : ℕ, 0 < n → 1/(n:ℝ) < ε →
      column h B.b x n = mass ch z U := by
  let T := test ch (one_cont H) (fiber_cont z)
  let V := includeRoot H z ⁻¹' U
  have v : IsClopen V := cl.preimage (include_cont z)
  let Q := T.piece V v
  let P : Potential (fun t => h (z.val.val,t)) :=
    ⟨Q.neg,Q.pos,Q.cn.mono (fun t ht => (same z t).symm.trans_le ht),
      Q.cp.mono (fun t ht => le_trans ht (same z t).le)⟩
  have val (t : I) : P.value t = Q.value t := by
    change (if h (z.val.val,t) ≤ 0 then Q.neg t else Q.pos t) =
      if H (z,t) ≤ 0 then Q.neg t else Q.pos t
    rw [same]
  have eq : mass ch z U = P.index 0 1 := by
    rw [Potential.index,val,val]
    exact T.evaluate v Q (T.prescribed _ v)
  rw [eq]
  apply column_near c B.cb z.val.val P
  · intro t e
    let x : Zeros H := ⟨(z,t),(same z t).symm.trans e⟩
    by_cases hx : x ∈ U
    · exact (B.pos x hz hx).ne'
    exact (B.neg x hz hx).ne
  · intro t e
    let r : Zeros (H ∘ fiber z) := ⟨t,(same z t).symm.trans e⟩
    have j : P.jump ⟨t,e⟩ = V.indicator T.j r := T.prescribed V v r
    rw [j]
    by_cases m : r ∈ V
    · have sign : 0 < B.b (z.val.val,t) := B.pos (includeRoot H z r) hz m
      rw [indicator_of_mem m,bit,if_neg (not_le.mpr sign)] <;> rfl
    have sign : B.b (z.val.val,t) < 0 := B.neg (includeRoot H z r) hz m
    rw [indicator_of_notMem m,bit,if_pos sign.le]
  intro t atEnd e
  let x : Zeros H := ⟨(z,t),(same z t).symm.trans e⟩
  exact B.neg x hz (fun m => atEnd.elim (ends x m).1 (ends x m).2)

end SquarePeg.JointBoundary
