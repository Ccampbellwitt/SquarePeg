import SquarePeg.BandLift
import SquarePeg.BandChoice

/-! # A separating component between two sets of contacts

If every connection between two edges meets both sets of contacts,
one component of the open band can be retained with constant opposite
values on the edges. The ambient space need not be compact.
-/

namespace SquarePeg.Exchange
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] [ConnectedSpace X]

/-- Removing either endpoint level leaves a connected set when the
intermediate values live on one connected region. -/
theorem band_side {W : X → ℝ} (hw : Continuous W) {U : Set X} (hu : IsConnected U)
    {c d : ℝ} (hne : d ≠ c) (inside : ∀ x ∈ U, W x ≠ c)
    (outside : ∀ x ∉ U, W x = c ∨ W x = d) :
    IsConnected {x | W x ≠ c} := by
  let V := {x | W x ≠ c}
  have openV : IsOpen V := isOpen_ne_fun hw continuous_const
  have sub : U ⊆ V := fun x hx => inside x hx
  have force (u v : Set X) (hv : IsOpen v) (ho : IsOpen u)
      (cover : V ⊆ u ∪ v) (dis : V ∩ (u ∩ v) = ∅) (inc : U ⊆ u) : V ⊆ u := by
    have eq : V ∩ v = {x | W x = d} ∩ uᶜ := by
      ext x
      constructor
      · rintro ⟨hx,hv'⟩
        have hxu : x ∉ u := fun h => Set.notMem_empty x (dis ▸
          (show x ∈ V ∩ (u ∩ v) from ⟨hx,h,hv'⟩))
        exact ⟨(outside x (fun h => hxu (inc h))).resolve_left hx,hxu⟩
      · rintro ⟨he,hn⟩
        have hx : x ∈ V := (show W x = d from he).trans_ne hne
        exact ⟨hx,(cover hx).resolve_left hn⟩
    have cl : IsClopen (V ∩ v) := ⟨by
      rw [eq]; exact (isClosed_eq hw continuous_const).inter ho.isClosed_compl,openV.inter hv⟩
    intro x hx
    refine (cover hx).resolve_right fun h => ?_
    obtain ⟨y,hy⟩ := hu.nonempty
    have hh := cl.eq_univ ⟨x,hx,h⟩
    rw [eq] at hh
    exact (show y ∈ {x | W x = d} ∩ uᶜ by rw [hh]; trivial).2 (inc hy)
  refine ⟨hu.nonempty.mono sub,isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro u v ho hv cover dis
  have inc := isPreconnected_iff_subset_of_disjoint.mp hu.isPreconnected u v ho hv
    (sub.trans cover) (Set.eq_empty_of_subset_empty (by
      rw [← dis]; exact fun _ h => ⟨sub h.1,h.2⟩))
  rcases inc with h | h
  · exact .inl (force _ _ hv ho cover dis h)
  · exact .inr (force _ _ ho hv (by rwa [union_comm]) (by rwa [inter_comm v]) h)

/-- A barrier is met by every connected set joining the two edges. -/
def Cuts (L R A : Set X) : Prop :=
  ∀ V : Set X, IsConnected V → (V ∩ L).Nonempty → (V ∩ R).Nonempty → (V ∩ A).Nonempty

omit [ConnectedSpace X] in
private theorem edge_value {W : X → ℝ} {L R A : Set X} {c : ℝ}
    (cut : Cuts L R A) (con : IsConnected {x | W x ≠ c}) (val : ∀ x ∈ A, W x = c) :
    (∀ x ∈ L, W x = c) ∨ (∀ x ∈ R, W x = c) := by
  by_contra! h
  obtain ⟨⟨l,hl,ne⟩,r,hr,ne'⟩ := h
  obtain ⟨x,hx,hA⟩ := cut _ con ⟨l,ne,hl⟩ ⟨r,ne',hr⟩
  exact hx (val x hA)

omit [ConnectedSpace X] in
private theorem binary_constant {W : X → ℝ} {A : Set X} (hw : Continuous W)
    (hA : IsPreconnected A) (bin : ∀ x ∈ A, W x = 0 ∨ W x = 1) :
    ∀ a ∈ A, ∀ b ∈ A, W a = W b := by
  have dir (a b : X) (ha : a ∈ A) (hb : b ∈ A) (h₁ : W a = 0) (h₂ : W b = 1) : False := by
    obtain ⟨x,hx,e⟩ := hA.intermediate_value ha hb hw.continuousOn
      (show (1/2:ℝ) ∈ Icc (W a) (W b) by rw [h₁,h₂]; norm_num)
    rcases bin x hx with h | h <;> linarith
  intro a ha b hb
  rcases bin a ha with h | h <;> rcases bin b hb with k | k
  · exact h.trans k.symm
  · exact (dir _ _ ha hb h k).elim
  · exact (dir _ _ hb ha k h).elim
  · exact h.trans k.symm

/-- Keep the original test on a single connected region. The resulting
function realizes opposite constants on the two edges, in either order.
The hypotheses about the two barriers do not impose an ordering on them. -/
theorem separating_band [LocallyConnectedSpace X]
    (H : I × X → X) (hH : Continuous H) (p : X)
    (h0 : ∀ x, H (0,x) = x) (h1 : ∀ x, H (1,x) = p)
    (f : X → ℝ) (hf : Continuous f) (bound : ∀ x, f x ∈ Icc (0:ℝ) 1)
    {L R A B : Set X} (left : L.Nonempty) (right : R.Nonempty)
    (ha : IsConnected A) (hb : IsConnected B)
    (fa : ∀ x ∈ A, f x = 0) (fb : ∀ x ∈ B, f x = 1)
    (cutA : Cuts L R A) (cutB : Cuts L R B)
    (reach : ∀ a ∈ A, ∀ b ∈ B, ∃ K : Set X, IsCompact K ∧ IsConnected K ∧ a ∈ K ∧ b ∈ K) :
    ∃ (U : Set X) (W : X → ℝ), IsOpen U ∧ IsConnected U ∧ Continuous W ∧
      (∀ x ∈ U, W x = f x ∧ f x ∈ Ioo (0:ℝ) 1) ∧
      (∀ x ∉ U, W x = 0 ∨ W x = 1) ∧
      (((∀ x ∈ L, W x = 0) ∧ ∀ x ∈ R, W x = 1) ∨
       ((∀ x ∈ L, W x = 1) ∧ ∀ x ∈ R, W x = 0)) := by
  obtain ⟨a,ha'⟩ := ha.nonempty
  obtain ⟨b,hb'⟩ := hb.nonempty
  obtain ⟨x,hx,W,hw,eq,out,ne⟩ := band_choice f hf bound a b (fa _ ha') (fb _ hb')
    (reach _ ha' _ hb') (band_lift H hH p h0 h1 f hf bound)
  let V := {z | 0 < f z ∧ f z < 1}
  let U := connectedComponentIn V x
  have sub : U ⊆ V := connectedComponentIn_subset _ _
  have op : IsOpen V := (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have con : IsConnected U :=
    ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩
  have ba (z) (hz : z ∈ A) := out z fun h => (sub h).1.ne (fa z hz).symm
  have bb (z) (hz : z ∈ B) := out z fun h => (sub h).2.ne (fb z hz)
  have s₀ := band_side hw con one_ne_zero
    (fun y hy => (eq y hy).trans_ne (sub hy).1.ne') out
  have s₁ := band_side hw con zero_ne_one (fun y hy => (eq y hy).trans_ne (sub hy).2.ne)
    (fun y hy => (out y hy).symm)
  have both (c : ℝ) (hc : c = 0 ∨ c = 1) :
      (∀ z ∈ L, W z = c) ∨ ∀ z ∈ R, W z = c := by
    have hs : IsConnected {z | W z ≠ c} := by rcases hc with rfl | rfl <;> assumption
    by_cases e : W a = c
    · exact edge_value cutA hs (fun y hy => (binary_constant hw ha.isPreconnected ba y hy a ha').trans e)
    · have e' : W b = c := by
        rcases ba _ ha' with g | g <;> rcases bb _ hb' with j | j <;>
          rcases hc with rfl | rfl <;> simp_all
      exact edge_value cutB hs (fun y hy => (binary_constant hw hb.isPreconnected bb y hy b hb').trans e')
  refine ⟨U,W,op.connectedComponentIn,con,hw,fun y hy => ⟨eq y hy,sub hy⟩,out,?_⟩
  obtain ⟨l,hl⟩ := left
  obtain ⟨r,hr⟩ := right
  rcases both 0 (.inl rfl) with h | h <;> rcases both 1 (.inr rfl) with k | k
  · exact (zero_ne_one ((h l hl).symm.trans (k l hl))).elim
  · exact .inl ⟨h,k⟩
  · exact .inr ⟨k,h⟩
  · exact (zero_ne_one ((h r hr).symm.trans (k r hr))).elim

end SquarePeg.Exchange
