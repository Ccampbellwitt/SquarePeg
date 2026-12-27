import SquarePeg.ArcReturnMedian

/-! Connected matching of actual triangles with opposite missing signs. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence
open scoped unitInterval

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def down : Circle := axis⁻¹

theorem down_coe : (down:ℂ) = -Complex.I := by
  rw [down,Circle.coe_inv_eq_conj,axis_coe, Complex.conj_I]

theorem down_ne : down ≠ 1 := by
  rw [down,Ne,inv_eq_one]
  exact axis_ne

theorem read_down {U V : ℂ} (nz : residual ρ U V ≠ 0)
    (hit : bearing (residual ρ U V) = down) :
    ρ (third U V) = 0 ∧ ρ (fourth U V) < 0 := by
  have e := Exchange.radial (residual ρ U V)
  rw [hit,down_coe] at e
  have a := congrArg Complex.re e
  have b := congrArg Complex.im e
  simp only [residual,Complex.mul_re,Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im,
    Complex.neg_re,Complex.neg_im,neg_zero,mul_zero,zero_mul,mul_one,zero_add,
    sub_zero,add_zero,mul_neg] at a b
  refine ⟨a.symm,?_⟩
  rw [← b]
  exact neg_neg_of_pos (norm_pos_iff.mpr nz)

/-- The second sweep uses the opposite ray of the same normalized test. -/
theorem exterior_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {l r : ℝ} (lp : 0 < l) (lh : l ≤ 1/2) (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ T : Set (Icc l r × Circle), IsCompact T ∧ IsConnected T ∧
      (∀ p ∈ T, let a := γ p.2
                let b := γ (rot p.2 p.1.val)
                third a b ∈ range γ ∧ ρ (fourth a b) < 0) ∧
      ∀ t, ∃ z, (t,z) ∈ T := by
  have lr := lh.trans rh
  haveI : ConnectedSpace (Icc l r) := isConnected_iff_connectedSpace.mp (isConnected_Icc lr)
  have m : Icc l r ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo lp rp
  have nz (t : Icc l r) (w : Circle) :
      residual ρ (γ w) (γ (rot w t.val)) ≠ 0 := fun e =>
    miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne w (m t.property))) e)
  let a : Icc l r := ⟨1/2,lh,rh⟩
  let H : Icc l r × Circle → Circle := fun p => test γ ρ p.1.val p.2
  have cu : Continuous (fun p : Icc l r × Circle => γ p.2) := c.comp continuous_snd
  have cv : Continuous (fun p : Icc l r × Circle => γ (rot p.2 p.1.val)) :=
    c.comp (rot_c continuous_snd (continuous_subtype_val.comp continuous_fst))
  have base := (continuous_const (y := Complex.I)).mul (cv.sub cu)
  have chH : Continuous H := by
    refine continuous_bearing (f := fun p : Icc l r × Circle =>
      residual ρ (γ p.2) (γ (rot p.2 p.1.val))) ?_ (fun p => nz p.1 p.2)
    exact (Complex.continuous_ofReal.comp (cr.comp (cu.add base))).add
      ((Complex.continuous_ofReal.comp (cr.comp (cv.add base))).mul continuous_const)
  obtain ⟨S,cs,con,level,proj⟩ :=
    RelativePhase.spanning_level (a := a) isClosed_empty chH wrap
      (fun _ e => e.elim) down down_ne
  refine ⟨S,cs,con,?_,proj⟩
  intro p hp
  obtain ⟨a,b⟩ := read_down (nz p.1 p.2) (level p hp)
  exact ⟨(bd _).mp a,b⟩

def FirstBlock (U V A B : ℂ) := U = third A B ∨ V = B

def SecondBlock (U V A B : ℂ) := U = A ∨ U = B ∨ V = A ∨ V = third A B

def Opposed (ρ : ℂ → ℝ) (U V A B : ℂ) : Prop :=
  U ≠ V ∧ A ≠ B ∧ ρ (third U V) = 0 ∧ 0 < ρ (fourth U V) ∧
  ρ (fourth A B) < 0 ∧ (FirstBlock U V A B ∨ SecondBlock U V A B)

theorem no_reverse_corner {U V A B : ℂ} (s : Opposed ρ U V A B)
    (u : U = third A B) (v : V = A) : False := by
  have e : third U V = fourth A B := by
    rw [u,v]; unfold third fourth
    linear_combination (A-B)*Complex.I_mul_I
  have k := s.2.2.1
  rw [e] at k
  exact s.2.2.2.2.1.ne k

theorem blocks_disjoint {U V A B : ℂ} (s : Opposed ρ U V A B)
    (r : FirstBlock U V A B) (b : SecondBlock U V A B) : False := by
  have n := SidePasting.E_ne s.2.1 (E := third A B) rfl
  rcases r with u|v
  · rcases b with h|h|h|h
    · exact n.1 (u.symm.trans h)
    · exact n.2 (u.symm.trans h)
    · exact no_reverse_corner s u h
    exact s.1 (u.trans h.symm)
  rcases b with h|h|h|h
  · have k := s.2.2.2.1
    rw [h,v] at k
    exact (not_lt_of_ge k.le) s.2.2.2.2.1
  · exact s.1 (h.trans v.symm)
  · exact s.2.1 (h.symm.trans v)
  exact n.2 (h.symm.trans v)

theorem fixed_block {X : Type*} [TopologicalSpace X] {K : Set X}
    {U V A B : X → ℂ} (cu : Continuous U) (cv : Continuous V)
    (ca : Continuous A) (cb : Continuous B) (cn : IsPreconnected K)
    (m : ∀ p ∈ K, Opposed ρ (U p) (V p) (A p) (B p)) :
    (∀ p ∈ K, FirstBlock (U p) (V p) (A p) (B p)) ∨
    (∀ p ∈ K, SecondBlock (U p) (V p) (A p) (B p)) := by
  have cc : Continuous (fun x => third (A x) (B x)) :=
    ca.add (continuous_const.mul (cb.sub ca))
  let L := {p | FirstBlock (U p) (V p) (A p) (B p)}
  let R := {p | SecondBlock (U p) (V p) (A p) (B p)}
  have cl : IsClosed L := (isClosed_eq cu cc).union (isClosed_eq cv cb)
  have cr : IsClosed R := (isClosed_eq cu ca).union ((isClosed_eq cu cb).union
    ((isClosed_eq cv ca).union (isClosed_eq cv cc)))
  have d : K ∩ (L ∩ R) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro p ⟨k,l,r⟩
    exact blocks_disjoint (m p k) l r
  exact (isPreconnected_iff_subset_of_disjoint_closed.mp cn L R cl cr
    (fun p h => (m p h).2.2.2.2.2) d).imp
      (fun e p h => e h) (fun e p h => e h)

abbrev MarkData := (ℝ × Circle) × I × I

def start (γ : Circle → ℂ) (j : MarkData) := γ j.1.2
def finish (γ : Circle → ℂ) (j : MarkData) := γ (rot j.1.2 j.1.1)

/-- Match the entire prescribed exterior family to one interior family,
without switching between the two permitted groups of shared vertices. -/
theorem pair_family {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    {a b : X → Circle} (ca : Continuous a) (cb : Continuous b)
    (ab : ∀ x, a x ≠ b x)
    (ext : ∀ x, third (γ (a x)) (γ (b x)) ∈ range γ ∧ ρ (fourth (γ (a x)) (γ (b x))) < 0) :
    ∃ (dir : Bool) (k : X → Circle) (K : Set (X × MarkData)), Continuous k ∧
      (∀ x, γ (k x) = third (γ (a x)) (γ (b x))) ∧ IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, AlignedMarks γ ρ dir (a p.1) (b p.1) (k p.1)
         p.2.1.1 p.2.1.2 p.2.2 ∧
        Opposed ρ (start γ p.2) (finish γ p.2) (γ (a p.1)) (γ (b p.1))) ∧
      (∀ x, ∃ j, (x,j) ∈ K) ∧
      ((∀ p ∈ K, FirstBlock (start γ p.2) (finish γ p.2) (γ (a p.1)) (γ (b p.1))) ∨
       (∀ p ∈ K, SecondBlock (start γ p.2) (finish γ p.2) (γ (a p.1)) (γ (b p.1)))) := by
  choose k hk using fun x => (ext x).1
  have ck : Continuous k := by
    apply (c.isClosedEmbedding inj).isEmbedding.continuous_iff.mpr
    change Continuous fun x => γ (k x)
    simp_rw [hk]
    exact (c.comp ca).add (continuous_const.mul ((c.comp cb).sub (c.comp ca)))
  have nc (x : X) := SidePasting.E_ne (inj.ne (ab x)) (hk x)
  obtain ⟨dir,K,ckp,cn,hits,onto⟩ := median_cover c inj cr pos bd miss wrap ca cb ck ab
    (fun x h => (nc x).1 (congrArg γ h.symm)) (fun x h => (nc x).2 (congrArg γ h.symm))
  have m (p : X × MarkData) (hp : p ∈ K) :
      Opposed ρ (start γ p.2) (finish γ p.2) (γ (a p.1)) (γ (b p.1)) := by
    obtain ⟨h,r,_,e⟩ := hits p hp
    refine ⟨inj.ne (rot_ne _ h).symm,inj.ne (ab _),(bd _).mpr r.1,r.2.1,(ext _).2,?_⟩
    unfold FirstBlock SecondBlock start finish
    rw [← hk]
    rcases e with (a1|a2)|(b1|b2)|(k1|k2)
    · exact .inr (.inl (congrArg γ a1.symm))
    · exact .inr (.inr (.inr (.inl (congrArg γ a2.symm))))
    · exact .inr (.inr (.inl (congrArg γ b1.symm)))
    · exact .inl (.inr (congrArg γ b2.symm))
    · exact .inl (.inl (congrArg γ k1.symm))
    · exact .inr (.inr (.inr (.inr (congrArg γ k2.symm))))
  refine ⟨dir,k,K,ck,hk,ckp,cn,fun p hp => ⟨hits p hp,m p hp⟩,onto,?_⟩
  have cu : Continuous fun p : X × MarkData => p.2.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_snd)
  have ch : Continuous fun p : X × MarkData => p.2.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_snd)
  exact fixed_block (U := fun p : X × MarkData => start γ p.2)
    (V := fun p => finish γ p.2) (A := fun p => γ (a p.1)) (B := fun p => γ (b p.1))
    (c.comp cu) (c.comp (rot_c cu ch)) ((c.comp ca).comp continuous_fst)
    ((c.comp cb).comp continuous_fst) cn.2 m

def SharesBoth (U V A B : ℂ) : Prop :=
  (U = A ∨ U = B ∨ U = third A B) ∧ (V = A ∨ V = B ∨ V = third A B)

/-- Exact switch possibilities, with the exterior triangle used as frame. -/
theorem switch_four {U V A B : ℂ} (s : Opposed ρ U V A B) (d : SharesBoth U V A B) :
    (U = A ∧ V = third A B) ∨ (U = B ∧ V = A) ∨
    (U = B ∧ V = third A B) ∨ (U = third A B ∧ V = B) := by
  rcases d with ⟨u|u|u,v|v|v⟩
  · exact (s.1 (u.trans v.symm)).elim
  · exact (blocks_disjoint s (.inr v) (.inl u)).elim
  · exact .inl ⟨u,v⟩
  · exact .inr (.inl ⟨u,v⟩)
  · exact (s.1 (u.trans v.symm)).elim
  · exact .inr (.inr (.inl ⟨u,v⟩))
  · exact (no_reverse_corner s u v).elim
  · exact .inr (.inr (.inr ⟨u,v⟩))
  · exact (s.1 (u.trans v.symm)).elim

theorem switch_location {U V A B : ℂ} (s : Opposed ρ U V A B) (d : SharesBoth U V A B) :
    let w := B-A
    let q := fourth U V - A
    q = (-1+Complex.I)*w ∨ q = -Complex.I*w ∨ q = -w ∨ q = (2+Complex.I)*w := by
  dsimp only
  rcases switch_four s d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left; unfold third fourth; linear_combination (B-U)*Complex.I_mul_I
  · right; left; unfold fourth; ring
  · right; right; left; unfold third fourth; linear_combination (U-A)*Complex.I_mul_I
  · right; right; right; unfold third fourth; linear_combination (A-V)*Complex.I_mul_I

def Locked {X : Type*} (K : Set X) (U V A B : X → ℂ) :=
  (∀ p ∈ K, U p = A p) ∨ (∀ p ∈ K, U p = B p) ∨
  (∀ p ∈ K, U p = third (A p) (B p)) ∨ (∀ p ∈ K, V p = A p) ∨
  (∀ p ∈ K, V p = B p) ∨ (∀ p ∈ K, V p = third (A p) (B p))

/-- No double match anywhere on this family locks one of the six roles. -/
theorem role_lock {X : Type*} [TopologicalSpace X] {K : Set X}
    {U V A B : X → ℂ} (cu : Continuous U) (cv : Continuous V)
    (ca : Continuous A) (cb : Continuous B) (cn : IsPreconnected K)
    (m : ∀ p ∈ K, Opposed ρ (U p) (V p) (A p) (B p))
    (no : ∀ p ∈ K, ¬ SharesBoth (U p) (V p) (A p) (B p)) : Locked K U V A B := by
  let C := fun x => third (A x) (B x)
  have cc : Continuous C := ca.add (continuous_const.mul (cb.sub ca))
  let R := fun (f : X → ℂ) => {p | f p = A p ∨ f p = B p ∨ f p = C p}
  have cl {f : X → ℂ} (cf : Continuous f) : IsClosed (R f) :=
    (isClosed_eq cf ca).union ((isClosed_eq cf cb).union (isClosed_eq cf cc))
  have sel {f : X → ℂ} (cf : Continuous f) (h : K ⊆ R f) :
      (∀ p ∈ K, f p = A p) ∨ (∀ p ∈ K, f p = B p) ∨ (∀ p ∈ K, f p = C p) := by
    have g := isPreconnected_iff_subset_of_disjoint_closed.mp cn
    have h1 : K ∩ ({p | f p = A p} ∩ {p | f p = B p ∨ f p = C p}) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro p ⟨hp,u,b|c⟩
      · exact (m p hp).2.1 (u.symm.trans b)
      exact (SidePasting.E_ne (m p hp).2.1 (E := C p) rfl).1 (c.symm.trans u)
    rcases g _ _ (isClosed_eq cf ca) ((isClosed_eq cf cb).union (isClosed_eq cf cc))
      h h1 with e|e
    · exact .inl (fun p hp => e hp)
    have h2 : K ∩ ({p | f p = B p} ∩ {p | f p = C p}) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro p ⟨hp,b,c⟩
      exact (SidePasting.E_ne (m p hp).2.1 (E := C p) rfl).2 (c.symm.trans b)
    exact .inr ((g _ _ (isClosed_eq cf cb) (isClosed_eq cf cc) e h2).imp
      (fun b p hp => b hp) (fun b p hp => b hp))
  have cover : K ⊆ R U ∪ R V := by
    intro p hp
    rcases (m p hp).2.2.2.2.2 with (e|e)|(e|e|e|e)
    · exact .inl (.inr (.inr e))
    · exact .inr (.inr (.inl e))
    · exact .inl (.inl e)
    · exact .inl (.inr (.inl e))
    · exact .inr (.inl e)
    exact .inr (.inr (.inr e))
  have d : K ∩ (R U ∩ R V) = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun p h => no p h.1 h.2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp cn _ _ (cl cu) (cl cv)
    cover d with h|h
  · rcases sel cu h with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr (sel cv h)))
end SquarePeg.ArcReturn
