import SquarePeg.DiameterArcs

/-!
# A connected cut of ordered chords meeting a diameter in both directions

The real coordinate of the sum of the endpoints varies linearly
with length. Both ends of the cut are on the original complementary
arcs even in the presence of arbitrary radial returns.
-/

noncomputable section
namespace SquarePeg.Bisector
open Set Exchange.DiameterTilt
open scoped unitInterval

abbrev Edge := ℂ × ℂ

def vec (a : Edge) := a.2 - a.1
def len (a : Edge) := ‖vec a‖
def total (a : Edge) := a.1 + a.2

theorem vec_cont : Continuous vec := continuous_snd.sub continuous_fst
theorem len_cont : Continuous len := vec_cont.norm
theorem total_cont : Continuous total := continuous_fst.add continuous_snd
theorem vec_swap (a) : vec a.swap = -vec a := neg_sub _ _ |>.symm
theorem len_swap (a) : len a.swap = len a := by rw [len,vec_swap,norm_neg]; rfl
theorem total_swap (a) : total a.swap = total a := add_comm _ _

def Split (P R : I → ℂ) (a : Edge) : Prop :=
  (a.1 ∈ range P ∧ a.2 ∈ range R) ∨ (a.2 ∈ range P ∧ a.1 ∈ range R)

def Cut (P R : I → ℂ) (q : ℝ) (K : Set Edge) : Prop :=
  IsCompact K ∧ IsConnected K ∧ ((0,1) : Edge) ∈ K ∧
  ∀ a ∈ K, a.swap ∈ K ∧ Split P R a ∧ 0 < len a ∧
    (total a).re - 1 = q * (len a - 1)

/-- The open range of q prevents the two same-end collapses. -/
theorem Arcs.cut {P R : I → ℂ} (h : Arcs P R) {q : ℝ} (hq : |q| < 1) :
    ∃ K, Cut P R q K := by
  let g := fun p : I × I => (P p.1,R p.2)
  have cg : Continuous g := (h.cp.comp continuous_fst).prodMk (h.cr.comp continuous_snd)
  let f := fun p => (total (g p)).re - 1 - q * (len (g p) - 1)
  have cf : Continuous f :=
    ((Complex.continuous_re.comp (total_cont.comp cg)).sub continuous_const).sub
      (continuous_const.mul ((len_cont.comp cg).sub continuous_const))
  have est (p : I × I) : |q * (len (g p) - 1)| ≤ 1 - len (g p) := by
    have h₁ : len (g p) ≤ 1 := h.bound p.1 p.2
    rw [abs_mul,abs_of_nonpos (sub_nonpos.mpr h₁),neg_sub]
    exact mul_le_of_le_one_left (sub_nonneg.mpr h₁) hq.le
  have dif (p : I × I) :
      -len (g p) ≤ (R p.2).re - (P p.1).re ∧ (R p.2).re - (P p.1).re ≤ len (g p) :=
    abs_le.mp (Complex.abs_re_le_norm (vec (g p)))
  have low (p : I × I) (hp : p.1 = 0 ∨ p.2 = 0) : f p ≤ 0 := by
    have e := (abs_le.mp (est p)).1
    obtain ⟨a,b⟩ := dif p
    change (P p.1 + R p.2).re - 1 - _ ≤ 0
    rw [Complex.add_re]
    rcases hp with k|k
    · have z : P p.1 = 0 := k ▸ h.p0
      rw [z,Complex.zero_re] at b ⊢; linarith
    · have z : R p.2 = 0 := k ▸ h.r0
      rw [z,Complex.zero_re] at a ⊢; linarith
  have high (p : I × I) (hp : p.1 = 1 ∨ p.2 = 1) : 0 ≤ f p := by
    have e := (abs_le.mp (est p)).2
    obtain ⟨a,b⟩ := dif p
    change 0 ≤ (P p.1 + R p.2).re - 1 - _
    rw [Complex.add_re]
    rcases hp with k|k
    · have z : P p.1 = 1 := k ▸ h.p1
      rw [z,Complex.one_re] at a ⊢; linarith
    · have z : R p.2 = 1 := k ▸ h.r1
      rw [z,Complex.one_re] at b ⊢; linarith
  obtain ⟨T,kt,ct,lo,hi,zero⟩ := rectangle f cf low high
  let A := g '' T
  have ka : IsCompact A := kt.image cg
  have ca : IsConnected A := ct.image _ cg.continuousOn
  have h₀ : ((0,1) : Edge) ∈ A := ⟨_,lo,Prod.ext h.p0 h.r1⟩
  have h₁ : ((1,0) : Edge) ∈ A := ⟨_,hi,Prod.ext h.p1 h.r0⟩
  have exactA (a : Edge) (ha : a ∈ A) :
      (a.1 ∈ range P ∧ a.2 ∈ range R) ∧ 0 < len a ∧ (total a).re - 1 = q * (len a - 1) := by
    obtain ⟨⟨u,v⟩,hp,rfl⟩ := ha
    have eq := sub_eq_zero.mp (zero _ hp)
    refine ⟨⟨⟨u,rfl⟩,⟨v,rfl⟩⟩,norm_pos_iff.mpr ?_,eq⟩
    intro e
    have er : R v = P u := sub_eq_zero.mp e
    obtain ⟨l,r⟩ := abs_lt.mp hq
    rcases h.joint u v er.symm with z|z <;>
      simp [g,total,len,vec,er,z] at eq <;> linarith
  refine ⟨A ∪ Prod.swap '' A,ka.union (ka.image continuous_swap),
    ca.union ⟨_,h₀,_,h₁,rfl⟩ (ca.image _ continuous_swap.continuousOn),.inl h₀,?_⟩
  rintro a (ha|⟨p,hp,rfl⟩)
  · obtain ⟨both,pos,level⟩ := exactA a ha
    exact ⟨.inr ⟨a,ha,rfl⟩,.inl both,pos,level⟩
  · obtain ⟨both,pos,level⟩ := exactA p hp
    rw [Prod.swap_swap,len_swap,total_swap]
    exact ⟨.inl hp,.inr both,pos,level⟩

end SquarePeg.Bisector
