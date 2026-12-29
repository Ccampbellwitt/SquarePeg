import SquarePeg.UniformBridges

/-! A bounded number of one-mark moves suffices in a protected open region.
No finiteness assumption on the number of components of an exact level. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange Slanted
open scoped unitInterval

def Box (W : Set Pair) (A B : Set Circle) : Prop :=
  IsOpen A ∧ IsPathConnected A ∧ IsOpen B ∧ IsPathConnected B ∧ A ×ˢ B ⊆ W

def Step (W : Set Pair) (p q : Pair) : Prop :=
  ∃ A B, Box W A B ∧ p ∈ A ×ˢ B ∧ q ∈ A ×ˢ B

theorem two_moves {W : Set Pair} {p q : Pair} (h : Step W p q) :
    ∃ (a : Path p.1 q.1) (b : Path p.2 q.2), ∀ s t, (a s,b t) ∈ W := by
  obtain ⟨A,B,⟨_,pa,_,pb,sub⟩,hp,hq⟩ := h
  obtain ⟨a,ha⟩ := pa.joinedIn _ hp.1 _ hq.1
  obtain ⟨b,hb⟩ := pb.joinedIn _ hp.2 _ hq.2
  exact ⟨a,b,fun s t => sub ⟨ha s,hb t⟩⟩

private theorem around {W : Set Pair} (op : IsOpen W) {p : Pair} (hp : p ∈ W) :
    ∃ A B, Box W A B ∧ p ∈ A ×ˢ B := by
  letI : LocPathConnectedSpace Circle :=
    (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
      (fun z => ⟨_,Circle.exp_arg z⟩)).locPathConnectedSpace
  obtain ⟨a,b,oa,ob,ha,hb,h⟩ := isOpen_prod_iff.mp op _ _ hp
  exact ⟨pathComponentIn p.1 a,pathComponentIn p.2 b,
    ⟨oa.pathComponentIn _,isPathConnected_pathComponentIn ha,
      ob.pathComponentIn _,isPathConnected_pathComponentIn hb,
      fun _ hz => h ⟨pathComponentIn_subset hz.1,pathComponentIn_subset hz.2⟩⟩,
    mem_pathComponentIn_self ha,mem_pathComponentIn_self hb⟩

/-- Membership at n consists of n+1 rectangular steps from p. -/
def reach (W : Set Pair) (p : Pair) : ℕ → Set Pair
  | 0 => {q | Step W p q}
  | n+1 => {q | ∃ a ∈ reach W p n, Step W a q}

private theorem last_step {W : Set Pair} {p q : Pair} {n : ℕ} (h : q ∈ reach W p n) :
    ∃ A B, Box W A B ∧ q ∈ A ×ˢ B ∧ A ×ˢ B ⊆ reach W p n := by
  cases n with
  | zero =>
    obtain ⟨A,B,b,hp,hq⟩ := h
    exact ⟨A,B,b,hq,fun _ hz => ⟨A,B,b,hp,hz⟩⟩
  | succ n =>
    obtain ⟨a,ha,A,B,b,hp,hq⟩ := h
    exact ⟨A,B,b,hq,fun _ hz => ⟨a,ha,A,B,b,hp,hz⟩⟩

theorem open_reach (W : Set Pair) (p : Pair) (n : ℕ) : IsOpen (reach W p n) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro q hq
  obtain ⟨A,B,b,h,sub⟩ := last_step hq
  exact ⟨_,sub,b.1.prod b.2.2.1,h⟩

theorem mono_reach (W : Set Pair) (p : Pair) : Monotone (reach W p) := by
  apply monotone_nat_of_le_succ
  intro n q h
  obtain ⟨A,B,b,hq,_⟩ := last_step h
  exact ⟨q,h,A,B,b,hq,hq⟩

/-- Connectedness alone suffices, including when the compact target
is a connected set of exact hits that is not known to be path connected. -/
theorem chain_cover {W C : Set Pair} {p : Pair} (op : IsOpen W)
    (conn : IsPreconnected C) (sub : C ⊆ W) (hp : p ∈ C) :
    C ⊆ ⋃ n, reach W p n := by
  let U := ⋃ n, reach W p n
  have ou : IsOpen U := isOpen_iUnion (open_reach W p)
  have ov : IsOpen (W \ U) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro q ⟨hq,hn⟩
    obtain ⟨A,B,b,m⟩ := around op hq
    refine ⟨A ×ˢ B,?_,b.1.prod b.2.2.1,m⟩
    intro z hz
    refine ⟨b.2.2.2.2 hz,?_⟩
    intro bad
    obtain ⟨n,rn⟩ := mem_iUnion.mp bad
    exact hn (mem_iUnion.mpr ⟨n+1,z,rn,A,B,b,hz,m⟩)
  obtain ⟨A,B,b,m⟩ := around op (sub hp)
  have inU : p ∈ U := mem_iUnion.mpr ⟨0,A,B,b,m,m⟩
  apply IsPreconnected.subset_left_of_subset_union ou ov
    (Set.disjoint_left.mpr (fun _ h k => k.2 h)) _ ⟨p,hp,inU⟩ conn
  intro y hy
  exact or_iff_not_imp_left.mpr fun no => ⟨sub hy,no⟩

theorem finite_box_cover {W K : Set Pair} {p : Pair} (op : IsOpen W)
    (ck : IsCompact K) (h : ∀ q ∈ K, JoinedIn W p q) : ∃ n, K ⊆ reach W p n := by
  apply ck.elim_directed_cover _ (open_reach W p) _ (mono_reach W p).directed_le
  intro q hq
  obtain ⟨a,ha⟩ := h q hq
  exact chain_cover op (isConnected_range a.continuous).2 (range_subset_iff.mpr ha)
    ⟨0,a.source⟩ ⟨1,a.target⟩

theorem finite_component_transfers {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (x : Pair) {δ : ℝ} (hd : 0 < δ) :
    ∃ (r : ℝ) (n : ℕ), 0 < r ∧ ∀ p : Pair, δ ≤ lengthAt γ p →
      marked γ ρ x p.1 p.2 = 1 → p ∈ reach (inside γ ρ ∩ {z | r < margin γ ρ z}) x n := by
  obtain ⟨r,rp,h⟩ := all_bridges d cg inj miss x hd
  let S := {p | δ ≤ lengthAt γ p}
  let K := S ∩ (fun p : Pair => marked γ ρ x p.1 p.2) ⁻¹' {1}
  have sub : S ⊆ distinct := by
    intro p hp e
    have l : 0 < lengthAt γ p := hd.trans_le hp
    simp [lengthAt,show p.1 = p.2 from e] at l
  have cs : IsClosed S := isClosed_le continuous_const (by unfold lengthAt; fun_prop)
  have ck : IsCompact K := ((mark_cont d cg inj miss x).mono sub
    |>.preimage_isClosed_of_isClosed cs isClosed_singleton).isCompact
  have cr := d.cont
  have cm : Continuous (margin γ ρ) := by unfold margin lengthAt first second; fun_prop
  have oi : IsOpen (inside γ ρ) :=
    (d.phase_cont cg inj miss).isOpen_inter_preimage distinct_open open_sector
  obtain ⟨n,hn⟩ := finite_box_cover (oi.inter (isOpen_lt (continuous_const (y := r)) cm))
    ck (p := x) (fun p hp => h p hp.1 hp.2)
  exact ⟨r,n,rp,fun _ a b => hn ⟨a,b⟩⟩

theorem finite_tilted_transfers {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ)) (ess : Essential ∅ (halfTest (phase γ ρ))) :
    ∃ (x : Pair) (k₀ ε r : ℝ) (n : ℕ), k₀ < 0 ∧ 0 < ε ∧ 0 < r ∧
      ∀ k ≤ k₀, ∃ (f : I → Position) (u v t : I), Gap k γ f u v ∧ t ∈ Ioo u v ∧
        Changes (readPhase (marked γ ρ x) ∘ f) u v ∧
        (∀ s ∈ Icc u v, ε ≤ lengthAt γ (f s).2) ∧
        direction γ ρ (f t).2 = Circle.exp (π/4) ∧
        (f t).2 ∈ reach (inside γ ρ ∩ {z | r < margin γ ρ z}) x n := by
  obtain ⟨x,_,em⟩ := mark_essential d cg inj miss ess
  obtain ⟨k₀,ε,neg,ep,scale⟩ := uniform_gap_scale cg inj
  obtain ⟨r,n,rp,bridge⟩ := finite_component_transfers d cg inj miss x ep
  refine ⟨x,k₀,ε,r,n,neg,ep,rp,?_⟩
  intro k hk
  obtain ⟨sep,sc⟩ := scale k hk
  obtain ⟨f,u,v,t,g,ht,j,h⟩ := tilted_hit d cg inj miss em sep
  exact ⟨f,u,v,t,g,ht,j,sc g,(marked_hit (p := (f t).2) h).2,
    bridge _ (sc g t (Ioo_subset_Icc_self ht)) h⟩

end SquarePeg.Quadrant
