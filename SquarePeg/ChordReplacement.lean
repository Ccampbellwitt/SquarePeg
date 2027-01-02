import SquarePeg.SquareReplacement

/-!
# A square-free cut by a straight chord

The retained set can fold in both coordinates. The vertical segment
lies on the supporting line. At positive abscissae the two sectors
are separated by at least half a right angle,
equivalently a gap of at least π/4.
-/

noncomputable section
namespace SquarePeg.Hollow
open Set

variable {k l a b : ℝ} {x y z t : V} {S : Set V}

/-- The gap between the two sloping boundaries is at least π/4. -/
structure Gap (k l : ℝ) : Prop where
  up : 0 ≤ k
  down : 0 ≤ l
  split : 1 ≤ k + l + k*l

def Zone (k l a b : ℝ) : Set V :=
  {p | 0 ≤ p.1 ∧ (0 < p.1 → a+k*p.1 ≤ p.2 ∨ p.2 ≤ b-l*p.1)}

def Cut (a b : ℝ) : Set V := {p | p.1 = 0 ∧ b < p.2 ∧ p.2 < a}

theorem Gap.flip (h : Gap k l) : Gap l k :=
  ⟨h.down,h.up,by linarith [h.split]⟩

/-- The third direction in a right-angle fan cannot lie in the
upper sector if the lower direction clears the other sector. -/
theorem Gap.fan (h : Gap k l) {u v : ℝ} (hu : 0 ≤ u) (hv : l*u < v) :
    u-v < k*(u+v) := by
  nlinarith [mul_le_mul_of_nonneg_right h.split hu,
    mul_lt_mul_of_pos_left hv (show 0 < 1+k by linarith [h.up])]

theorem Gap.no_corner (h : Gap k l) (hx : x ∈ Cut a b)
    (hy : y ∈ Zone k l a b) (hz : z ∈ Zone k l a b) (ht : t ∈ Zone k l a b)
    (q : Quad x y z t) : False := by
  obtain ⟨he,hb,ha⟩ := hx
  have u := hy.1
  have v := hz.1
  have pos : 0 < y.1 + z.1 := by
    by_contra! hn
    exact q.ne (Prod.ext (by linarith) (by linarith [q.zx]))
  have h₁ : 0 < y.1 → l*y.1 < z.1 := by
    intro hp
    rcases hy.2 hp with h'|h'
    · nlinarith [q.zx,mul_nonneg h.up u]
    linarith [q.zx]
  have h₂ : 0 < z.1 → k*z.1 < y.1 := by
    intro hp
    rcases hz.2 hp with h'|h'
    · linarith [q.zy]
    nlinarith [q.zy,mul_nonneg h.down v]
  have yu : 0 < y.1 := by
    by_contra! hn
    linarith [h₂ (by linarith),mul_nonneg h.up v]
  have zv : 0 < z.1 := by
    by_contra! hn
    linarith [h₁ yu,mul_nonneg h.down u]
  have hx' : t.1 = y.1 + z.1 := by linarith [q.tx,q.zx]
  have hy' : t.2 = x.2 + y.1 - z.1 := by linarith [q.ty,q.zx]
  rcases ht.2 (by linarith) with h'|h' <;> rw [hx',hy'] at h'
  · linarith [h.fan u (h₁ yu)]
  · linarith [h.flip.fan v (h₂ zv)]

/-- A new square on the retained set and the chord would already
have all four vertices in the retained set. -/
theorem Gap.cut (h : Gap k l) (hs : S ⊆ Zone k l a b)
    (hn : ¬ HasSquare S) : ¬ HasSquare (S ∪ Cut a b) := by
  have sub : S ∪ Cut a b ⊆ Zone k l a b := by
    intro p hp
    rcases hp with hp|hp
    · exact hs hp
    exact ⟨hp.1.ge,fun h' => (h'.ne hp.1.symm).elim⟩
  have keep (p q r w : V) (hp : p ∈ S ∪ Cut a b) (hq : q ∈ S ∪ Cut a b)
      (hr : r ∈ S ∪ Cut a b) (hw : w ∈ S ∪ Cut a b) (he : Quad p q r w) : p ∈ S :=
    hp.resolve_right (fun hc => h.no_corner hc (sub hq) (sub hr) (sub hw) he)
  rintro ⟨x,hx,y,hy,z,hz,t,ht,q⟩
  exact hn ⟨x,keep x y z t hx hy hz ht q,y,keep y t x z hy ht hx hz q.next,
    z,keep z x t y hz hx ht hy q.next.next.next,
    t,keep t z y x ht hz hy hx q.next.next,q⟩

end SquarePeg.Hollow
