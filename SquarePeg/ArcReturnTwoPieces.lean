import SquarePeg.ArcReturnEqualInside

/-! Connected families of inward translates meeting prescribed sets of endpoints. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {u : Circle × Circle}

def Covers (ρ : ℂ → ℝ) (k : ℝ) (G D : Set ℂ) :=
  ∃ K : Set (ℂ × ℂ), IsCompact K ∧ IsConnected K ∧
    (∀ p ∈ K, p.1 ∈ G ∧ p.2 ∈ G ∧ Inner ρ k p.1 p.2) ∧
    ∀ w ∈ D, ∃ p ∈ K, w = p.1 ∨ w = p.2

theorem inner_cover (c : Continuous γ) (ends : EndPair γ ρ k u)
    {D : Set ℂ} (cd : IsCompact D) (sub : D ⊆ range γ)
    (safe : ∀ w ∈ D, w ≠ γ u.1 ∧ w ≠ γ u.2) :
    Covers ρ k (range γ) D := by
  let J := γ ⁻¹' D
  have cj : IsCompact J := (cd.isClosed.preimage c).isCompact
  let R := ℝ × Circle × Circle
  let F := fun p : R × Circle => monitor p.1.2.1 p.1.1 p.2 p.2 p.2
  let G := fun p : R × Circle => monitor p.1.2.2 (1-p.1.1) p.2 p.2 p.2
  have cf : Continuous F := monitor_cont continuous_snd continuous_snd continuous_snd
    (continuous_fst.comp (continuous_snd.comp continuous_fst))
    (continuous_fst.comp continuous_fst)
  have cg : Continuous G := monitor_cont continuous_snd continuous_snd continuous_snd
    (continuous_snd.comp (continuous_snd.comp continuous_fst))
    (continuous_const.sub (continuous_fst.comp continuous_fst))
  let e : R := (0,u)
  have h : ({e} : Set R) ×ˢ J ⊆ {p | F p < 0} ∩ {p | 0 < G p} := by
    rintro ⟨v,m⟩ ⟨he,hm⟩
    change v = e at he
    subst v
    have a := safe _ hm
    have ok : Avoid u m :=
      ⟨fun eq => a.1 (congrArg γ eq),fun eq => a.2 (congrArg γ eq)⟩
    refine ⟨sparse_left (triple_safe ok).1,?_⟩
    change 0 < monitor u.2 (1-0) m m m
    rw [sub_zero]
    exact sparse_right (triple_safe ok).2
  obtain ⟨A,B,oa,_,ea,db,ok⟩ := generalized_tube_lemma isCompact_singleton cj
    ((isOpen_lt cf continuous_const).inter (isOpen_lt continuous_const cg)) h
  obtain ⟨δ,dp,ball⟩ := Metric.isOpen_iff.mp oa e (ea (mem_singleton e))
  obtain ⟨t,v,dep,S,cs,con,all,hl,hr⟩ := ends δ dp
  let j := fun p : ℝ × Circle => (γ p.2,γ (rot p.2 p.1))
  have cc : Continuous j :=
    (c.comp continuous_snd).prodMk (c.comp (rot_c continuous_snd continuous_fst))
  refine ⟨j '' S,cs.image cc,con.image _ cc.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨mem_range_self _,mem_range_self _,all p hp⟩
  intro w hw
  obtain ⟨m,rfl⟩ := sub hw
  have a := ok (show ((t,v),m) ∈ A ×ˢ B from ⟨ball dep,db hw⟩)
  have cm : Continuous (fun p : ℝ × Circle => monitor p.2 p.1 m m m) :=
    monitor_cont continuous_const continuous_const continuous_const continuous_snd continuous_fst
  obtain ⟨p,hp,eq⟩ := con.isPreconnected.intermediate_value hl hr cm.continuousOn
    (show (0:ℝ) ∈ Icc (F ((t,v),m)) (G ((t,v),m)) from ⟨a.1.le,a.2.le⟩)
  refine ⟨j p,⟨p,hp,rfl⟩,?_⟩
  have a' : m = p.2 ∨ m = rot p.2 p.1 := by simpa only [or_self] using monitor_match eq
  exact a'.imp (congrArg γ) (congrArg γ)

/-- No inward translate of the chosen ratio can use W as either endpoint. -/
def Unused (ρ : ℂ → ℝ) (k : ℝ) (G : Set ℂ) (W : ℂ) :=
  ∀ U ∈ G, ∀ V ∈ G, Inner ρ k U V → W ≠ U ∧ W ≠ V

theorem unused_end (c : Continuous γ) (ends : EndPair γ ρ k u)
    {W : ℂ} (w : W ∈ range γ) (ban : Unused ρ k (range γ) W) :
    W = γ u.1 ∨ W = γ u.2 := by
  by_contra! h
  obtain ⟨_,_,_,ok,hit⟩ := inner_cover c ends (isCompact_singleton (x := W))
    (singleton_subset_iff.mpr w) (by rintro _ rfl; exact h)
  obtain ⟨p,hp,e⟩ := hit W (mem_singleton _)
  obtain ⟨a,b,i⟩ := ok _ hp
  exact e.elim (ban _ a _ b i).1 (ban _ a _ b i).2

theorem quadrant_unused {W : ℂ} (g : Quadrant γ ρ W) :
    Unused ρ k (range γ) W := by
  intro U hu V hv a
  constructor
  · rintro rfl
    obtain ⟨e,_,cone,inside⟩ := g
    have h := (inside _ a.1).1
    rw [third,add_sub_cancel_left,mul_left_comm,Complex.I_mul_re] at h
    linarith [(cone _ hv).2]
  · rintro rfl
    exact quadrant_finish g hu a.2.1

variable {G A B : Set ℂ} {X Z : ℂ}
structure Cut (G A B : Set ℂ) (X Z : ℂ) : Prop where
  ca : IsClosed A
  cb : IsClosed B
  union : A ∪ B = G
  meet : A ∩ B = {X,Z}
  ne : X ≠ Z
  left : (A \ B).Nonempty
  right : (B \ A).Nonempty

theorem Cut.flip (s : Cut G A B X Z) : Cut G B A X Z :=
  ⟨s.cb,s.ca,(union_comm _ _).trans s.union,(inter_comm _ _).trans s.meet,
    s.ne,s.right,s.left⟩

theorem Cut.member (s : Cut G A B X Z) : X ∈ G ∧ Z ∈ G := by
  have a : X ∈ A ∩ B := by rw [s.meet]; simp
  have b : Z ∈ A ∩ B := by rw [s.meet]; simp
  rw [← s.union]
  exact ⟨Or.inl a.1,Or.inl b.1⟩

theorem Cut.safe (s : Cut G A B X Z) {w : ℂ} (h : w ∈ A \ B) :
    w ∈ G ∧ w ≠ X ∧ w ≠ Z := by
  have n : w ∉ A ∩ B := fun a => h.2 a.2
  rw [s.meet,mem_insert_iff,mem_singleton_iff,not_or] at n
  exact ⟨s.union ▸ (show w ∈ A ∪ B from Or.inl h.1),n⟩

theorem two_end_cover (c : Continuous γ) (ends : EndPair γ ρ k u)
    (x : X ∈ range γ) (z : Z ∈ range γ) (ne : X ≠ Z)
    (bx : Unused ρ k (range γ) X) (bz : Unused ρ k (range γ) Z)
    {D : Set ℂ} (cd : IsCompact D)
    (safe : ∀ w ∈ D, w ∈ range γ ∧ w ≠ X ∧ w ≠ Z) :
    Covers ρ k (range γ) D := by
  apply inner_cover c ends cd (fun w h => (safe w h).1)
  intro w hw
  obtain ⟨_,px,pz⟩ := safe w hw
  rcases unused_end c ends x bx with i|i <;>
    rcases unused_end c ends z bz with j|j
  · exact (ne (i.trans j.symm)).elim
  · exact ⟨fun a => px (a.trans i.symm),fun a => pz (a.trans j.symm)⟩
  · exact ⟨fun a => pz (a.trans j.symm),fun a => px (a.trans i.symm)⟩
  · exact (ne (i.trans j.symm)).elim
end SquarePeg.ArcReturn
