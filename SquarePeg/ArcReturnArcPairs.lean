import SquarePeg.ArcReturnTwoPieces

/-! Two excluded marks force one orientation covering the two entire open arcs. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {G A B : Set ℂ} {X Z : ℂ}

theorem fixed_piece {K : Set (ℂ × ℂ)} (con : IsConnected K)
    (s : Cut G A B X Z) {f : ℂ × ℂ → ℂ} (cf : Continuous f)
    (ok : ∀ p ∈ K, f p ∈ G ∧ f p ≠ X ∧ f p ≠ Z) :
    (∀ p ∈ K, f p ∈ A \ B) ∨ (∀ p ∈ K, f p ∈ B \ A) := by
  have clear (p : ℂ × ℂ) (h : p ∈ K) : f p ∉ A ∩ B := by
    rw [s.meet,mem_insert_iff,mem_singleton_iff]
    exact not_or.mpr (ok p h).2
  have dis : K ∩ (f ⁻¹' A ∩ f ⁻¹' B) = ∅ :=
    eq_empty_of_forall_notMem (fun p a => clear p a.1 a.2)
  have cov : K ⊆ f ⁻¹' A ∪ f ⁻¹' B := by
    intro p h
    have m := (ok p h).1
    rw [← s.union] at m
    exact m
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp con.isPreconnected _ _
    (s.ca.preimage cf) (s.cb.preimage cf) cov dis with l|r
  · exact .inl fun p h => ⟨l h,fun b => clear p h ⟨l h,b⟩⟩
  exact .inr fun p h => ⟨r h,fun a => clear p h ⟨a,r h⟩⟩

def Spans (ρ : ℂ → ℝ) (k : ℝ) (A B : Set ℂ) : Prop :=
  (∀ U ∈ A \ B, ∃ V ∈ B \ A, Inner ρ k U V) ∧
  (∀ V ∈ B \ A, ∃ U ∈ A \ B, Inner ρ k U V)

theorem spans_at (s : Cut G A B X Z) (bx : Unused ρ k G X) (bz : Unused ρ k G Z)
    {D : Set ℂ} (h : Covers ρ k G D)
    (l : ∃ w ∈ D, w ∈ A \ B) (r : ∃ w ∈ D, w ∈ B \ A) :
    (∀ w ∈ D, ∃ U ∈ A \ B, ∃ V ∈ B \ A, Inner ρ k U V ∧ (w = U ∨ w = V)) ∨
    (∀ w ∈ D, ∃ U ∈ B \ A, ∃ V ∈ A \ B, Inner ρ k U V ∧ (w = U ∨ w = V)) := by
  obtain ⟨K,_,con,ok,hit⟩ := h
  have a (p : ℂ × ℂ) (hp : p ∈ K) : p.1 ∈ G ∧ p.1 ≠ X ∧ p.1 ≠ Z := by
    obtain ⟨u,v,i⟩ := ok p hp
    exact ⟨u,(bx _ u _ v i).1.symm,(bz _ u _ v i).1.symm⟩
  have b (p : ℂ × ℂ) (hp : p ∈ K) : p.2 ∈ G ∧ p.2 ≠ X ∧ p.2 ≠ Z := by
    obtain ⟨u,v,i⟩ := ok p hp
    exact ⟨v,(bx _ u _ v i).2.symm,(bz _ u _ v i).2.symm⟩
  rcases fixed_piece con s continuous_fst a with i|i <;>
    rcases fixed_piece con s continuous_snd b with j|j
  · obtain ⟨w,h,m⟩ := r
    obtain ⟨p,hp,e⟩ := hit w h
    exact (m.2 (e.elim (fun eq => eq.symm ▸ (i p hp).1) (fun eq => eq.symm ▸ (j p hp).1))).elim
  · left
    intro w h
    obtain ⟨p,hp,e⟩ := hit w h
    exact ⟨_,i p hp,_,j p hp,(ok p hp).2.2,e⟩
  · right
    intro w h
    obtain ⟨p,hp,e⟩ := hit w h
    exact ⟨_,i p hp,_,j p hp,(ok p hp).2.2,e⟩
  · obtain ⟨w,h,m⟩ := l
    obtain ⟨p,hp,e⟩ := hit w h
    exact (m.2 (e.elim (fun eq => eq.symm ▸ (i p hp).1) (fun eq => eq.symm ▸ (j p hp).1))).elim

def Admits (ρ : ℂ → ℝ) (k : ℝ) (A B : Set ℂ) (w : ℂ) :=
  ∃ U ∈ A \ B, ∃ V ∈ B \ A, Inner ρ k U V ∧ (w = U ∨ w = V)

theorem failure (bad : ¬Spans ρ k A B) :
    ∃ w, (w ∈ A \ B ∨ w ∈ B \ A) ∧ ¬ Admits ρ k A B w := by
  by_contra! a
  apply bad
  constructor
  · intro w h
    obtain ⟨U,_,V,v,i,e⟩ := a w (.inl h)
    rcases e with e|e
    · exact ⟨_,v,e.symm ▸ i⟩
    exact (h.2 (e.symm ▸ v.1)).elim
  intro w h
  obtain ⟨U,u,V,_,i,e⟩ := a w (.inr h)
  rcases e with e|e
  · exact (h.2 (e.symm ▸ u.1)).elim
  exact ⟨_,u,e.symm ▸ i⟩

theorem spans_either (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    (s : Cut (range γ) A B X Z)
    (bx : Unused ρ k (range γ) X) (bz : Unused ρ k (range γ) Z) :
    Spans ρ k A B ∨ Spans ρ k B A := by
  by_contra! no
  obtain ⟨u,ends⟩ := end_pair c inj cr bd miss wrap kp
  obtain ⟨a,ha⟩ := s.left
  obtain ⟨b,hb⟩ := s.right
  obtain ⟨p,hp,np⟩ := failure no.1
  obtain ⟨q,hq,nq⟩ := failure no.2
  let D : Set ℂ := {a,b,p,q}
  have cd : IsCompact D := (Set.toFinite D).isCompact
  have safe (w) (hw : w ∈ D) : w ∈ range γ ∧ w ≠ X ∧ w ≠ Z := by
    simp only [D,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact s.safe ha
    · exact s.flip.safe hb
    · exact hp.elim (fun m => s.safe m) (fun m => s.flip.safe m)
    · exact hq.elim (fun m => s.flip.safe m) (fun m => s.safe m)
  have h := two_end_cover c ends s.member.1 s.member.2 s.ne bx bz cd safe
  rcases spans_at s bx bz h ⟨a,by simp [D],ha⟩ ⟨b,by simp [D],hb⟩ with d|d
  · exact np (d p (by simp [D]))
  exact nq (d q (by simp [D]))
end SquarePeg.ArcReturn
