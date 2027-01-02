import SquarePeg.HollowExclusion
import SquarePeg.HugelmeyerHypothesis

/-!
# Local replacement for finding a square on a compact trace

Choose a compact set of possible changes and any fixed open cover of
that set. If one can make arbitrarily localized replacements which
have a square but have none within any one cover element, then the
original compact set already has a positive square.
-/

noncomputable section
namespace SquarePeg.Hollow
open Set

def HasSquare (S : Set V) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, ∃ t ∈ S, Quad x y z t

theorem square_on_iff (γ : AddCircle (1 : ℝ) → V) :
    InscribesSquareOn γ ↔ HasSquare (range γ) := by
  constructor
  · rintro ⟨s,t,hn,h₁,h₂⟩
    exact ⟨γ s,mem_range_self _,γ t,mem_range_self _,_,h₁,_,h₂,hn,
      by simp [hugS1,quarterTurn,sub_eq_add_neg],by simp [hugS1,quarterTurn],
      by simp [hugS2,quarterTurn,sub_eq_add_neg],by simp [hugS2,quarterTurn]⟩
  · rintro ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,z,hz,w,hw,h⟩
    have h₁ : z = hugS1 (γ s) (γ t) := Prod.ext
      (by simpa [hugS1,quarterTurn,sub_eq_add_neg] using h.zx)
      (by simpa [hugS1,quarterTurn] using h.zy)
    have h₂ : w = hugS2 (γ s) (γ t) := Prod.ext
      (by simpa [hugS2,quarterTurn,sub_eq_add_neg] using h.tx)
      (by simpa [hugS2,quarterTurn] using h.ty)
    exact ⟨s,t,h.ne,h₁ ▸ hz,h₂ ▸ hw⟩

theorem Slower.exclusion {f : ℝ → ℝ} (hf : Slower f) :
    ¬ HasSquare (point f '' Ioi 0) := by
  rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,h⟩
  exact hf.no_quad ha hb hc hd h

variable {ι : Type*} {S K : Set V} {U : ι → Set V}

abbrev Four := V × V × V × V

/-- Include zero-size solutions to give a closed set. -/
def balanced : Set Four := {p |
    p.2.2.1 = hugS1 p.1 p.2.1 ∧ p.2.2.2 = hugS2 p.1 p.2.1}

theorem balanced_closed : IsClosed balanced := by
  apply IsClosed.inter
  · apply isClosed_eq
    · fun_prop
    · unfold hugS1 quarterTurn
      fun_prop
  · apply isClosed_eq
    · fun_prop
    · unfold hugS2 quarterTurn
      fun_prop

theorem Quad.balanced_mem {x y z t} (h : Quad x y z t) : (x,y,z,t) ∈ balanced := by
  refine ⟨Prod.ext ?_ ?_,Prod.ext ?_ ?_⟩
  · simpa [hugS1,quarterTurn,sub_eq_add_neg] using h.zx
  · simpa [hugS1,quarterTurn] using h.zy
  · simpa [hugS2,quarterTurn,sub_eq_add_neg] using h.tx
  · simpa [hugS2,quarterTurn] using h.ty

/-- If the trace has no square, all squares with a new vertex near
the compact change set lie in one of the prescribed neighborhoods. -/
theorem localize (hs : IsCompact S) (hk : IsCompact K) (hks : K ⊆ S)
    (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i)
    (hbad : ¬ HasSquare S) :
    ∃ W : Set V, IsOpen W ∧ K ⊆ W ∧
      ∀ x ∈ W, ∀ y ∈ S ∪ W, ∀ z ∈ S ∪ W, ∀ t ∈ S ∪ W, Quad x y z t →
      ∃ i, x ∈ U i ∧ y ∈ U i ∧ z ∈ U i ∧ t ∈ U i := by
  let N := balancedᶜ ∪ ⋃ i, U i ×ˢ U i ×ˢ U i ×ˢ U i
  have hn : IsOpen N := balanced_closed.isOpen_compl.union (isOpen_iUnion
    (fun i => (ho i).prod ((ho i).prod ((ho i).prod (ho i)))))
  have good : K ×ˢ S ×ˢ S ×ˢ S ⊆ N := by
    rintro ⟨x,y,z,t⟩ ⟨hx,hy,hz,ht⟩
    by_cases h : (x,y,z,t) ∈ balanced
    · change z = hugS1 x y ∧ t = hugS2 x y at h
      obtain ⟨rfl,rfl⟩ := h
      by_cases hxy : x = y
      · subst y
        obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hx)
        refine Or.inr (mem_iUnion.mpr ⟨i,hi,hi,?_,?_⟩)
        · simpa [hugS1,quarterTurn,← Prod.zero_eq_mk] using hi
        · simpa [hugS2,quarterTurn,← Prod.zero_eq_mk] using hi
      · exact (hbad ⟨x,hks hx,y,hy,_,hz,_,ht,hxy,
          by simp [hugS1,quarterTurn,sub_eq_add_neg],by simp [hugS1,quarterTurn],
          by simp [hugS2,quarterTurn,sub_eq_add_neg],by simp [hugS2,quarterTurn]⟩).elim
    · exact Or.inl h
  obtain ⟨A,B,oa,ob,hA,hB,hab⟩ := generalized_tube_lemma hk (hs.prod (hs.prod hs)) hn good
  obtain ⟨C,D,oc,od,hC,hD,hcd⟩ := generalized_tube_lemma hs (hs.prod hs) ob hB
  obtain ⟨E,F,oe,of',hE,hF,hef⟩ := generalized_tube_lemma hs hs od hD
  let W := A ∩ C ∩ E ∩ F
  have hW : K ⊆ W := fun x hx =>
    ⟨⟨⟨hA hx,hC (hks hx)⟩,hE (hks hx)⟩,hF (hks hx)⟩
  refine ⟨W,((oa.inter oc).inter oe).inter of',hW,?_⟩
  intro x hx y hy z hz t ht h
  have hy' : y ∈ C := hy.elim (fun h => hC h) (fun h => h.1.1.2)
  have hz' : z ∈ E := hz.elim (fun h => hE h) (fun h => h.1.2)
  have ht' : t ∈ F := ht.elim (fun h => hF h) (fun h => h.2)
  have hN : (x,y,z,t) ∈ N := hab ⟨hx.1.1.1,hcd ⟨hy',hef ⟨hz',ht'⟩⟩⟩
  exact mem_iUnion.mp (hN.resolve_left (fun hn => hn h.balanced_mem))

/-- Arbitrarily local changes with a square somewhere and none
confined to a single chart suffice for the exact original conclusion. -/
theorem replacement (hs : IsCompact S) (hk : IsCompact K) (hks : K ⊆ S)
    (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i)
    (hT : ∀ W : Set V, IsOpen W → K ⊆ W →
      ∃ T ⊆ S ∪ W, HasSquare T ∧ ∀ i, ¬ HasSquare (T ∩ U i)) :
    HasSquare S := by
  by_contra hn
  obtain ⟨W,ow,kw,h⟩ := localize hs hk hks ho hc hn
  obtain ⟨T,ht,⟨x,hx,y,hy,z,hz,t,ht',he⟩,hsq⟩ := hT W ow kw
  have keep (a b c d : V) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) (hd : d ∈ T)
      (hg : Quad a b c d) : a ∈ S := by
    rcases ht ha with h₁|h₁
    · exact h₁
    obtain ⟨i,ia,ib,ic,id⟩ := h a h₁ b (ht hb) c (ht hc) d (ht hd) hg
    exact (hsq i ⟨a,⟨ha,ia⟩,b,⟨hb,ib⟩,c,⟨hc,ic⟩,d,⟨hd,id⟩,hg⟩).elim
  exact hn ⟨x,keep x y z t hx hy hz ht' he,y,keep y t x z hy ht' hx hz he.next,
    z,keep z x t y hz hx ht' hy he.next.next.next,
    t,keep t z y x ht' hz hy hx he.next.next,he⟩

/-- Version for the project's circle parametrization. -/
theorem replacement_on {γ : AddCircle (1 : ℝ) → V} (cg : Continuous γ)
    (hk : IsCompact K) (hks : K ⊆ range γ)
    (ho : ∀ i, IsOpen (U i)) (hc : K ⊆ ⋃ i, U i)
    (hT : ∀ W : Set V, IsOpen W → K ⊆ W →
      ∃ T ⊆ range γ ∪ W, HasSquare T ∧ ∀ i, ¬ HasSquare (T ∩ U i)) :
    InscribesSquareOn γ :=
  (square_on_iff γ).mpr (replacement (isCompact_range cg) hk hks ho hc hT)

end SquarePeg.Hollow
