import SquarePeg.ProfilePeaks

/-!
# The cost of repeated drops on one arm

Let G be a nondecreasing cumulative bound. Whenever the second
height drops by m over an interval, G must grow at rate at least m
on its final subintervals. One can take G to be the integral of
any upper bound for the height drops across each point.

At a record on the first arm the step extends beyond the record's
abscissa by exactly m. Retaining the square of this excess pays for
possible overlap with the next interval, without bounding variation.
-/

noncomputable section
namespace SquarePeg.DropCost
open Set Real ProfileSteps ProfilePeaks

variable {A B : Set Point} {R X P T : ℝ} {a b d c : Point} {G : ℝ → ℝ}

structure Record (A : Set Point) (a : Point) : Prop where
  mem : a ∈ A
  pos : 0 < a.2
  peak : ∀ b ∈ A, b.1 < a.1 → b.2 < a.2

theorem record (h : IsCompact A) (hb : b ∈ A) (hy : 0 < b.2) :
    ∃ a, Record A a ∧ a.1 ≤ b.1 ∧ b.2 ≤ a.2 := by
  let K := A ∩ {a | a.1 ≤ b.1}
  have k : IsCompact K := h.inter_right (isClosed_le continuous_fst continuous_const)
  have kb : b ∈ K := ⟨hb,show b.1 ≤ b.1 from le_rfl⟩
  obtain ⟨z,hz,top⟩ := k.exists_isMaxOn ⟨b,kb⟩ continuous_snd.continuousOn
  let L := K ∩ {a | z.2 ≤ a.2}
  have l : IsCompact L := k.inter_right (isClosed_le continuous_const continuous_snd)
  obtain ⟨a,⟨ha,ya⟩,bot⟩ := l.exists_isMinOn ⟨z,hz,show z.2 ≤ z.2 from le_rfl⟩ continuous_fst.continuousOn
  change z.2 ≤ a.2 at ya
  have le : b.2 ≤ a.2 := (top kb).trans ya
  refine ⟨a,⟨ha.1,hy.trans_le le,?_⟩,ha.2,le⟩
  intro x hx lt
  by_contra! e
  exact lt.not_le (bot (show x ∈ L from ⟨⟨hx,lt.le.trans ha.2⟩,ya.trans e⟩))

structure Cost (B : Set Point) (T : ℝ) (G : ℝ → ℝ) : Prop where
  base : 0 ≤ G 0
  mono : MonotoneOn G (Icc (0:ℝ) T)
  charge : ∀ d ∈ B, ∀ c ∈ B, 0 < d.1 → c.1 ≤ T → c.2 < d.2 →
    ∀ x ∈ Icc d.1 c.1, (d.2-c.2) * (c.1-x) ≤ G c.1 - G x

/-- Bounding the last interval loss by half the square of the
previous excess. The next height may exceed the height at b. -/
theorem transfer (g : Cost B T G) (hd : d ∈ B) (hc : c ∈ B)
    (e : Step a b d c) (lt : b.2 < a.2) (bound : c.1 ≤ T)
    {z : Point} (zx : z.1 ≤ b.1) (zy : b.2 ≤ z.2)
    {s ε : ℝ} (prev : z.2^2 + s^2 ≤ 2 * G (z.1+s) + ε)
    (hz : 0 ≤ z.1+s) (end' : z.1+s ≤ c.1) :
    a.2^2 + (a.2-b.2)^2 + 2 * (a.2-b.2) * (a.1-b.1-a.2) ≤ 2 * G c.1 + ε := by
  let y := max d.1 (z.1+s)
  have dc : d.1 ≤ c.1 := by linarith only [e.shift₁,e.shift₂,e.long,e.low,e.high,lt]
  have hy : y ∈ Icc d.1 c.1 := ⟨le_max_left _ _,max_le dc end'⟩
  have le := g.mono ⟨hz,end'.trans bound⟩ ⟨e.other.le.trans hy.1,hy.2.trans bound⟩
    (le_max_right d.1 (z.1+s))
  have cost := g.charge d hd c hc e.other bound (by linarith only [e.diff,lt]) y hy
  rw [← e.diff] at cost
  have zz : b.2^2 ≤ z.2^2 := pow_le_pow_left₀ e.high.le zy _
  have reg : c.1 - d.1 = a.1 - b.1 := by linarith only [e.shift₁,e.shift₂]
  have loss : 2 * (a.2-b.2) * (y-d.1) ≤ s^2 := by
    rcases le_total (z.1+s) d.1 with h|h
    · simp only [y,max_eq_left h,sub_self,mul_zero]
      exact sq_nonneg _
    · rw [show y = z.1+s from max_eq_right h]
      have le' : z.1+s-d.1 ≤ s - (a.2-b.2) := by linarith only [zx,e.shift₂]
      linarith only [mul_le_mul_of_nonneg_left le' (sub_nonneg.mpr lt.le),
        sq_nonneg (s-(a.2-b.2)),sq_nonneg (a.2-b.2)]
  linarith only [prev,zz,loss,le,cost,congrArg (fun u => (a.2-b.2)*u) reg]

/-- One step inward from a record, followed by the first attainment
of the peak up to b. The outer endpoint depends only on this step. -/
theorem advance (f : Leads A B R) (hX : X ≤ R) (cap : Cap A X P)
    (g : Cost B (X+P) G) (r : Record A a) (hx : a.1 ≤ X) :
    ∃ z, Record A z ∧ z.1 < a.1-a.2 ∧
    ∃ m ∈ Ioo (0:ℝ) a.2, ∀ s ∈ Icc (0:ℝ) z.2, ∀ ε : ℝ,
      z.2^2 + s^2 ≤ 2 * G (z.1+s) + ε →
      a.2^2 + m^2 < 2 * G (a.1+m) + ε := by
  obtain ⟨b,hb,d,hd,c,hc,e⟩ := f.next a r.mem (hx.trans hX) r.pos
  obtain ⟨lt,_,loss,_⟩ := inward e r.pos
  obtain ⟨z,rz,zx,zy⟩ := record f.compact hb e.high
  have drop := r.peak b hb lt
  have small := r.peak z rz.mem (zx.trans_lt lt)
  have bound : c.1 ≤ X+P := by
    linarith only [hx,cap a r.mem hx,e.shift₁,e.high]
  refine ⟨z,rz,by linarith only [zx,loss],a.2-b.2,
    ⟨sub_pos.mpr drop,sub_lt_self _ e.high⟩,?_⟩
  intro s hs ε prev
  have h := transfer g hd hc e drop bound zx zy prev
    (add_nonneg (f.pos z rz.mem rz.pos).le hs.1)
    (by linarith only [hs.2,zx,loss,e.shift₁,small,drop])
  rw [show a.1 + (a.2-b.2) = c.1 by linarith only [e.shift₁]]
  have t := mul_pos (sub_pos.mpr drop) (sub_pos.mpr loss)
  linarith only [h,t]

theorem approximate (f : Leads A B R) (hX : X ≤ R) (cap : Cap A X P)
    (g : Cost B (X+P) G) {δ : ℝ} (n : ℕ)
    (r : Record A a) (hx : a.1 ≤ X) (e : a.1 ≤ n * δ) :
    ∃ s ∈ Icc (0:ℝ) a.2, a.2^2 + s^2 ≤ 2 * G (a.1+s) + δ^2 := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at e
    exact ((f.pos a r.mem r.pos).not_le e).elim
  | succ n ih =>
    rw [Nat.cast_succ] at e
    rcases le_or_gt a.2 δ with le|lt
    · have l := (f.pos a r.mem r.pos).le
      have k := r.pos.le.trans (cap a r.mem hx)
      have h : a.1 ≤ X+P := hx.trans (le_add_of_nonneg_right k)
      have pos := g.base.trans (g.mono ⟨le_rfl,l.trans h⟩ ⟨l,h⟩ l)
      refine ⟨0,⟨le_rfl,r.pos.le⟩,?_⟩
      rw [add_zero]
      linarith only [pos,pow_le_pow_left₀ r.pos.le le 2]
    · obtain ⟨z,rz,h,m,hm,step⟩ := advance f hX cap g r hx
      obtain ⟨s,hs,j⟩ := ih rz (by linarith only [h,r.pos,hx])
        (by linarith only [h,e,lt])
      exact ⟨m,⟨hm.1.le,hm.2.le⟩,(step s hs _ j).le⟩

theorem excess (f : Leads A B R) (hX : X ≤ R) (cap : Cap A X P)
    (g : Cost B (X+P) G) (r : Record A a) (hx : a.1 ≤ X) :
    ∃ m ∈ Ioo (0:ℝ) a.2, a.2^2 + m^2 ≤ 2 * G (a.1+m) := by
  obtain ⟨z,rz,h,m,hm,step⟩ := advance f hX cap g r hx
  refine ⟨m,hm,?_⟩
  by_contra! bad
  let δ := √(a.2^2 + m^2 - 2 * G (a.1+m))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr bad)
  obtain ⟨n,hn⟩ := exists_nat_ge (z.1 / δ)
  obtain ⟨s,hs,ok⟩ := approximate f hX cap g n rz (by linarith only [hx,h,r.pos])
    ((div_le_iff₀ hδ).mp hn)
  have t := step s hs _ ok
  unfold δ at t
  rw [Real.sq_sqrt (sub_nonneg.mpr bad.le)] at t
  linarith only [t]

/-- A strictly positive height forces a strict cost bound over the
interval enlarged by at most the peak on the first arm. -/
theorem bound (f : Leads A B R) (hX : X ≤ R) (cap : Cap A X P)
    (g : Cost B (X+P) G) (ha : a ∈ A) (hx : a.1 ≤ X) (hp : 0 < a.2) :
    a.2^2 < 2 * G (X+P) := by
  obtain ⟨z,rz,zx,zy⟩ := record f.compact ha hp
  obtain ⟨m,hm,e⟩ := excess f hX cap g rz (zx.trans hx)
  have lo := add_nonneg (f.pos z rz.mem rz.pos).le hm.1.le
  have hi := add_le_add (zx.trans hx) (hm.2.le.trans (cap z rz.mem (zx.trans hx)))
  have k := g.mono ⟨lo,hi⟩ ⟨lo.trans hi,le_rfl⟩ hi
  linarith only [e,k,sq_pos_of_pos hm.1,pow_le_pow_left₀ hp.le zy 2]

/-- It suffices to control the cost up to X and the largest rate
of growth on the overhang. Completing a square bounds the loss. -/
theorem truncated (f : Leads A B R) (hX : X ≤ R) (cap : Cap A X P)
    (g : Cost B (X+P) G) {J : ℝ}
    (tail : ∀ m ∈ Icc (0:ℝ) P, G (X+m) ≤ G X + m*J)
    (ha : a ∈ A) (hx : a.1 ≤ X) (hp : 0 < a.2) :
    a.2^2 ≤ 2 * G X + J^2 := by
  obtain ⟨z,rz,zx,zy⟩ := record f.compact ha hp
  obtain ⟨m,hm,e⟩ := excess f hX cap g rz (zx.trans hx)
  have lo := add_nonneg (f.pos z rz.mem rz.pos).le hm.1.le
  have mp := hm.2.le.trans (cap z rz.mem (zx.trans hx))
  have mid := add_le_add_right (zx.trans hx) m
  have hi := add_le_add_left mp X
  have k := g.mono ⟨lo,mid.trans hi⟩ ⟨lo.trans mid,hi⟩ mid
  linarith only [e,k,tail m ⟨hm.1.le,mp⟩,sq_nonneg (J-m),pow_le_pow_left₀ hp.le zy 2]

end SquarePeg.DropCost
end
