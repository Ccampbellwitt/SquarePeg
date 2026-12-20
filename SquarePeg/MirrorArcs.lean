import SquarePeg.MirrorReading

/-! Two compact arcs with noncoincident endpoint readings. -/
noncomputable section
namespace SquarePeg.Mirror
open Set Real Encounter
open scoped ComplexConjugate unitInterval

def seg (u v : ℝ) (s : I) := u + (s:ℝ)*(v-u)

theorem cseg (u v) : Continuous (seg u v) :=
  continuous_const.add (continuous_subtype_val.mul continuous_const)

theorem begin_seg (u v) : seg u v 0 = u := by simp [seg]
theorem end_seg (u v) : seg u v 1 = v := by simp [seg]

theorem seg_mem {u v : ℝ} (h : u < v) (s : I) : seg u v s ∈ Icc u v := by
  have a := mul_nonneg s.property.1 (sub_nonneg.mpr h.le)
  have b := mul_le_of_le_one_left (sub_nonneg.mpr h.le) s.property.2
  unfold seg
  constructor <;> linarith

theorem seg_strict {u v : ℝ} (h : u < v) {s : I} (m : s ∈ Ioo (0:I) 1) :
    seg u v s ∈ Ioo u v := by
  have a := mul_pos (show (0:ℝ) < s from m.1) (sub_pos.mpr h)
  have b := mul_lt_of_lt_one_left (sub_pos.mpr h) (show (s:ℝ) < 1 from m.2)
  unfold seg
  constructor <;> linarith

namespace Reading
variable (d : Reading)

def loop : Loop where
  U := d.L ∘ seg d.c (d.r+1)
  V := d.L ∘ seg d.r d.c
  cu := d.cL.comp (cseg _ _)
  cv := d.cL.comp (cseg _ _)
  start := by simp [begin_seg,end_seg,L,d.wrap,d.data.per]
  finish := by simp [begin_seg,end_seg]

theorem represent {z : ℂ} (h : z ∈ d.loop.trace) :
    ∃ s ∈ Icc d.r (d.r+1), d.L s = z := by
  rcases h with ⟨x,rfl⟩|⟨x,rfl⟩
  · have e := seg_mem d.data.short x
    exact ⟨_,⟨d.data.rc.le.trans e.1,e.2⟩,rfl⟩
  have e := seg_mem d.data.rc x
  exact ⟨_,⟨e.1,e.2.trans d.data.short.le⟩,rfl⟩

theorem anti : height d.R d.R = -height d.R Complex.I := by
  have h := swap_height d.unit Complex.I
  rwa [swap_C] at h

theorem sheets {n : ℤ} (m : d.φ d.r - d.φ d.c = n) :
    Sheets d.loop n (height d.R Complex.I) := by
  constructor
  · apply Complex.ext <;> simp [loop,L,begin_seg,d.data.atC]
  · apply Complex.ext <;> simp [loop,L,end_seg,d.data.per,d.wrap,d.data.atR,m,d.anti]
  intro k p z h e
  obtain ⟨v,b,rfl⟩ := d.represent h
  obtain ⟨u,a,w⟩ := d.represent e
  rw [Complex.ofReal_intCast] at w
  exact d.no_deck u v a b k p w

theorem separated : height d.R Complex.I ≠ 0 := by
  intro h
  obtain ⟨n,p,m⟩ := d.turn
  have k := d.sheets m
  apply k.deck n p _ (d.loop.u 0)
  refine .inl ⟨1,?_⟩
  rw [k.left,k.right,h]
  simp

end Reading
end SquarePeg.Mirror
