import SquarePeg.CubicalFaces

/-!
# Localizing the parity to a part of the zero set

A vertex weight may vary away from colored cells. Where it is constant,
the weighted charge is still closed. A side face can be discarded if
each of its cells is uncolored or has weight zero.
-/

namespace SquarePeg.Cubical
open Finset

variable {ι : Type*} [DecidableEq ι] {l : List ι} {s : Finset ι}
    {x y : Node ι} {N : ℕ} {t : ι}

def marked (f : ι → Node ι → Bit) (l : List ι) (w : Node ι → Bit) : Form ι :=
  fun s x => w x * charge f l s x

/-- A common binary label on the whole cell in at least one equation. -/
def Quiet (f : ι → Node ι → Bit) (l : List ι) (s : Finset ι) (x : Node ι) : Prop :=
  ∃ i ∈ l, ∃ c, ∀ y, Corner s x y → f i y = c

variable {f g : ι → Node ι → Bit} {w v : Node ι → Bit}

theorem Quiet.zero (h : Quiet f l s x) : charge f l s x = 0 := by
  obtain ⟨_,hi,_,hc⟩ := h
  exact charge_zero hi hc

/-- When the cell is quiet, all its faces are quiet. Otherwise the
weight must have the same value at neighboring base points. -/
theorem marked_closed (h : Quiet f l s x ∨ ∀ y, Corner s x y → w y = w x) :
    cob (marked f l w) s x = 0 := by
  have he : cob (marked f l w) s x = w x * cob (charge f l) s x := by
    rw [cob,cob,mul_sum]
    apply sum_congr rfl
    intro i hi
    simp only [diff,marked,mul_sub]
    rcases h with ⟨j,hj,c,hc⟩|hw
    · have hu : charge f l (s.erase i) (x+axis i 1) = 0 :=
        charge_zero hj (c := c) (fun y hy => hc y (hy.of_top hi))
      rw [hu,mul_zero,mul_zero]
    rw [hw _ (Corner.top hi x)]
  rw [he,charge_closed,mul_zero]

/-- Agreement on the relevant face suffices to compare two charges.
The origins can differ by a translation in an unused direction. -/
theorem charge_shift (a : Node ι) (he : ∀ i ∈ l, ∀ z, Corner s x z →
    f i (z+a) = g i z) : charge f l s (x+a) = charge g l s x := by
  induction l generalizing s x with
  | nil => rfl
  | cons j l ih =>
    rw [charge,charge]
    apply sum_congr rfl
    intro i hi
    have h₁ := ih (x := x+axis i 1) (s := s.erase i) (fun k hk z hz =>
      he k (List.mem_cons_of_mem j hk) z (hz.of_top hi))
    have h₂ := ih (x := x) (s := s.erase i) (fun k hk z hz =>
      he k (List.mem_cons_of_mem j hk) z hz.of_bot)
    simp only [diff]
    rw [add_right_comm x a,h₁,h₂,he j (List.mem_cons_self ..) _ (Corner.top hi x),
      he j (List.mem_cons_self ..) _ (Corner.base s x)]

theorem marked_slice (ht : t ∉ l) (a : Node ι)
    (he : ∀ i ∈ l, ∀ z : Node ι, z t = 0 → f i (z+a) = g i z)
    (hw : ∀ z : Node ι, z t = 0 → w (z+a) = v z) :
    box N l (marked f l w l.toFinset) a = box N l (marked g l v l.toFinset) 0 := by
  conv_lhs => arg 4; rw [← zero_add a]
  rw [← box_shift]
  apply box_slice ht
  intro y hy
  have hh : t ∉ l.toFinset := by simpa using ht
  unfold marked
  rw [hw _ hy,charge_shift (g := g) a (fun i hi z hz =>
    he i hi z (((hz t).2.2 hh).trans hy))]

private theorem uncharged_side {i : ι} {G : Form ι} (hl : l.Nodup)
    (hx : ∀ j ∈ l.erase i, x j = 0)
    (stop : ∀ y, (∀ j ∈ l.erase i, y j < N) → y i = x i →
      G (l.toFinset.erase i) y = 0) :
    box N (l.erase i) (G (l.toFinset.erase i)) x = 0 := by
  by_contra hn
  obtain ⟨y,hy,hd,he⟩ := box_witness (hl.erase i) hx hn
  exact hy (stop y hd (he i hl.not_mem_erase))

/-- Flux on two end faces agrees when the cochain is closed inside
and the other faces contribute zero. -/
theorem ends_eq {G : Form ι} (hl : (t::l).Nodup)
    (loc : ∀ x : Node ι, (∀ i ∈ t::l, x i < N) → cob G (t::l).toFinset x = 0)
    (side : ∀ i ∈ l, ∀ x : Node ι, (∀ j ∈ (t::l).erase i, x j < N) →
      (x i = 0 ∨ x i = N) → G ((t::l).toFinset.erase i) x = 0) :
    box N l (G l.toFinset) 0 = box N l (G l.toFinset) (axis t N) := by
  have h0 : box N (t::l) (cob G (t::l).toFinset) 0 = 0 := by
    by_contra hn
    obtain ⟨x,hx,hd,-⟩ := box_witness hl (fun _ _ => rfl) hn
    exact hx (loc x hd)
  rw [stokes,sum_eq_single_of_mem t (by simp)] at h0
  · have ht : t ∉ l.toFinset := by simpa using hl.notMem
    rw [List.erase_cons_head,List.toFinset_cons,erase_insert ht,zero_add] at h0
    exact (sub_eq_zero.mp h0).symm
  · intro i hi he
    have hm := (List.mem_cons.mp (List.mem_toFinset.mp hi)).resolve_left he
    have hh : ∀ j ∈ (t::l).erase i, axis i N j = 0 := by
      intro j hj
      exact axis_off (fun hc => hl.not_mem_erase (hc ▸ hj)) _
    have hu := uncharged_side (N := N) (G := G) hl hh
      (fun x hx hx' => side i hm x hx (.inr (hx'.trans (axis_apply i N))))
    have hb := uncharged_side (N := N) (G := G) (i := i) (x := 0) hl
      (fun _ _ => rfl) (fun x hx hx' => side i hm x hx (.inl hx'))
    rw [zero_add,hu,hb,sub_zero]

end SquarePeg.Cubical
