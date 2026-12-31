import SquarePeg.OrderedObservers

/-! # Signed degrees on the diagonal and side cylinders

The carrier coefficients may be arbitrary integers. Probe weights come
from whole model clusters. The planar height construction and conservation
on the actual Jordan curve are paper hypotheses.
-/
namespace SquarePeg.DoubleProjection
open Set LocalDegree AnglePassage

inductive Event where
  | carrier (weight : ℤ)
  | probe (sign : ℤ)
open Event

abbrev Row := List Event

def charge : Row → ℤ
  | [] => 0
  | carrier r :: l => r + charge l
  | probe _ :: l => charge l

def probeSum : Row → ℤ
  | [] => 0
  | carrier _ :: l => probeSum l
  | probe z :: l => z + probeSum l

/-- The signed probe prefix before each carrier in side order is one. -/
def Prefix : Row → ℤ → Prop
  | [], _ => True
  | carrier _ :: l, p => p = 1 ∧ Prefix l p
  | probe z :: l, p => Prefix l (p+z)

def Valid (l : Row) := Prefix l 0 ∧ probeSum l = 0

def difference : Row → ℤ → ℤ → ℤ
  | [], _, _ => 0
  | carrier r :: l, d, s => difference l d (s+r)
  | probe z :: l, d, s => z*(d-s) + difference l d s

theorem prefix_identity (l : Row) (d s p : ℤ) (ok : Prefix l p) :
    difference l d s =
      probeSum l * (d-s-charge l) + (1-p)*charge l := by
  induction l generalizing s p with
  | nil => simp [difference, probeSum, charge]
  | cons e l ih =>
    cases e with
    | carrier r =>
      obtain ⟨hp,hl⟩ := (show p = 1 ∧ Prefix l p from ok)
      rw [difference, ih (s+r) p hl, probeSum, charge, hp]
      ring
    | probe z =>
      rw [difference, ih s (p+z) ok, probeSum, charge]
      ring

theorem local_charge (l : Row) (h : Valid l) (d s : ℤ) :
    difference l d s = charge l := by
  rw [prefix_identity l d s 0 h.1,h.2]
  ring

/-- A lower probe sees the full current tip in diagonal order. -/
def flux : List Row → ℤ → ℤ
  | [], _ => 0
  | l :: ls, h => (h+charge l)*difference l (h+charge l) h + flux ls (h+charge l)

def finish : List Row → ℤ → ℤ
  | [], h => h
  | l :: ls, h => finish ls (h+charge l)

def squares : List Row → ℤ
  | [] => 0
  | l :: ls => charge l ^ 2 + squares ls

theorem flux_identity (ls : List Row) (ok : ∀ l ∈ ls, Valid l) (h : ℤ) :
    2 * flux ls h = finish ls h ^ 2 - h ^ 2 + squares ls := by
  induction ls generalizing h with
  | nil => simp [flux,finish,squares]
  | cons l ls ih =>
    have tail := ih (fun m hm => ok m (List.mem_cons_of_mem l hm)) (h+charge l)
    rw [flux,finish,squares,local_charge l (ok l (List.mem_cons_self ..))]
    linarith only [tail]

theorem squares_nonneg (ls : List Row) : 0 ≤ squares ls := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih => exact add_nonneg (sq_nonneg _) ih

theorem vanishing (ls : List Row) (ok : ∀ l ∈ ls, Valid l)
    (balance : flux ls 0 = 0) : ∀ l ∈ ls, charge l = 0 := by
  have zero : squares ls = 0 := by
    have eq := flux_identity ls ok 0
    rw [balance] at eq
    linarith only [eq, sq_nonneg (finish ls 0), squares_nonneg ls]
  clear ok balance
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [squares] at zero
    have h : charge l = 0 := by nlinarith [squares_nonneg ls]
    have t : squares ls = 0 := by simpa [h] using zero
    intro m hm
    rcases List.mem_cons.mp hm with rfl | m'
    · exact h
    · exact ih t m m'

/-- Localize with the weight at the original marked seed. -/
theorem original_component {K : Type*} [MetricSpace K]
    {w : Weight K ℤ} {p : K} (pos : PositiveAt w p)
    {J : Set K} (cj : IsClosed J)
    (rows : ∀ U, IsClopen U → Disjoint U J →
      ∃ ls : List Row, (∀ l ∈ ls, Valid l) ∧ flux ls 0 = 0 ∧
        ∃ l ∈ ls, charge l = w.val U) :
    (connectedComponent p ∩ J).Nonempty := by
  apply meets pos cj
  intro U c away
  obtain ⟨ls,valid,bal,l,hl,hw⟩ := rows U c away
  exact le_of_eq (hw.symm.trans (vanishing ls valid bal l hl))

theorem side_collision {A B C Q : ℂ} {G : Set ℂ}
    (tri : C-A = Complex.I*(B-A)) (partner : Q = B+C-A)
    (probeHit : C + Complex.I*(A-C) ∈ G) : Q ∈ G := by
  have a : A-C = -Complex.I*(B-A) := by
    rw [neg_mul, ← tri]
    ring
  have e : Q = C + Complex.I*(A-C) := by
    rw [a, partner, ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring
  rw [e]
  exact probeHit

theorem strict_quadrant {q b : ℝ} (q0 : 0 ≤ q) (b0 : 0 ≤ b)
    (nz : 0 < q^2+b^2) (vertical : q = 0 → b ≤ 0) (horizontal : b = 0 → q ≤ 0) :
    0 < q ∧ 0 < b := by
  by_cases h : q = 0
  · have e := le_antisymm (vertical h) b0
    simp [h,e] at nz
  by_cases k : b = 0
  · exact False.elim (h (le_antisymm (horizontal k) q0))
  exact ⟨lt_of_le_of_ne q0 (Ne.symm h),lt_of_le_of_ne b0 (Ne.symm k)⟩

/-- On a single compact crossing, every step spends at least e in total
horizontal advance and height loss. A wall at the right prevents escape.
The height h of the first outward hit need not be continuous. -/
theorem no_first_hit_descent {h : ℝ → ℝ} {a c δ e : ℝ}
    (ac : a ≤ c) (small : h a < δ) (pos : 0 < e)
    (nn : ∀ x ∈ Icc a c, 0 ≤ h x)
    (wall : ∀ x ∈ Icc a c, c - δ ≤ x → h a < h x)
    (step : ∀ x ∈ Icc a c, h x ≤ h a →
      ∃ b q : ℝ, 0 < b ∧ b ≤ h x ∧ 0 < q ∧ e ≤ b+q ∧ h (x+b) ≤ h x - q) :
    False := by
  have walk : ∀ n : ℕ, ∃ x ∈ Icc a c, h x ≤ h a ∧ (n : ℝ)*e ≤ x-a+h a-h x := by
    intro n
    induction n with
    | zero => exact ⟨a,⟨le_rfl,ac⟩,le_rfl,by simp⟩
    | succ n ih =>
      obtain ⟨x,hx,lo,used⟩ := ih
      have left : x < c - δ := lt_of_not_ge fun z => (not_le_of_gt (wall x hx z)) lo
      obtain ⟨b,q,hb,top,hq,cost,drop⟩ := step x hx lo
      refine ⟨x+b,⟨hx.1.trans (by linarith),by linarith⟩,by linarith,?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨n,t⟩ := exists_nat_gt ((c-a+h a)/e)
  obtain ⟨x,hx,_,used⟩ := walk n
  have bound := (div_lt_iff₀ pos).mp t
  linarith [hx.2,nn x hx]

end SquarePeg.DoubleProjection
