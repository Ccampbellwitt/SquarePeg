import SquarePeg.DiameterCut
import SquarePeg.CompactSlopes

/-!
# A family of perpendicular pairs on each tilted diameter cut

Use the signed difference of lengths and the difference of the
vertical coordinates of the endpoint sums on one invariant family.
The selected compact connected subset realizes all slopes in a given
bounded interval. If both differences vanish, the same pair works
for all slopes.
-/

noncomputable section
namespace SquarePeg.Bisector
open Set
open scoped unitInterval

abbrev Pair := Edge × Edge

def dir (a : Edge) := vec a / (len a : ℂ)
def delta (p : Pair) := len p.2 - len p.1
def disp (p : Pair) := total p.2 - total p.1
def step (p : Pair) : Pair := (p.2,p.1.swap)

theorem delta_cont : Continuous delta :=
  (len_cont.comp continuous_snd).sub (len_cont.comp continuous_fst)
theorem disp_cont : Continuous disp :=
  (total_cont.comp continuous_snd).sub (total_cont.comp continuous_fst)

theorem delta_step (p) : delta (step p) = -delta p := by
  simp [delta,step,len_swap]
theorem disp_step (p) : disp (step p) = -disp p := by
  simp [disp,step,total_swap]

variable {P R : I → ℂ} {K : Set Edge} {q : ℝ}

theorem Cut.pos (h : Cut P R q K) (a) (ha : a ∈ K) : 0 < len a :=
  (h.2.2.2 a ha).2.2.1

theorem Cut.horizontal (h : Cut P R q K) {p : Pair} (hp : p ∈ K ×ˢ K) :
    (disp p).re = q * delta p := by
  rw [disp,Complex.sub_re,delta]
  linarith [(h.2.2.2 _ hp.1).2.2.2,(h.2.2.2 _ hp.2).2.2.2]

theorem Cut.quarters (h : Cut P R q K) :
    ∃ S : Set Pair, IsCompact S ∧ IsConnected S ∧ S ⊆ K ×ˢ K ∧
      (∀ p ∈ S, dir p.2 = Complex.I * dir p.1) ∧ ∀ p ∈ S, step p ∈ S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h.1
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp h.2.1
  let s := fun a : K => (⟨a.val.swap,(h.2.2.2 _ a.property).1⟩ : K)
  let v := fun a : K => dir a
  have hs : Continuous s := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  have hi : Function.Involutive s := fun a => Subtype.ext (Prod.swap_swap _)
  have hv : Continuous v :=
    (vec_cont.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (len_cont.comp continuous_subtype_val))
      (fun a => Complex.ofReal_ne_zero.mpr (h.pos _ a.property).ne')
  have unit (a : K) : ‖v a‖ = 1 := by
    change ‖dir a.val‖ = 1
    rw [dir,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.pos _ a.property)]
    exact div_self (h.pos _ a.property).ne'
  have odd (a : K) : v (s a) = -v a := by
    change dir a.val.swap = -dir a.val
    rw [dir,dir,vec_swap,len_swap,neg_div]
  obtain ⟨S,k,c,per,rot⟩ := Quarter.quarter_pairs s hs hi v hv unit odd
  let F := fun p : K × K => (p.1.val,p.2.val)
  have hf : Continuous F := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  refine ⟨F '' S,k.image hf,c.image F hf.continuousOn,?_,?_,?_⟩
  · rintro _ ⟨p,_,rfl⟩; exact ⟨p.1.property,p.2.property⟩
  · rintro _ ⟨p,hp,rfl⟩; exact per p hp
  · rintro _ ⟨p,hp,rfl⟩; exact ⟨_,rot p hp,rfl⟩

/-- A square on this cut or a strict longer second chord throughout a
connected compact set covering every requested slope. -/
theorem Cut.slopes (h : Cut P R q K) {b : ℝ} (hb : 0 < b) :
    ∃ W : Set Pair, IsCompact W ∧ IsConnected W ∧ W ⊆ K ×ˢ K ∧
      (∀ p ∈ W, dir p.2 = Complex.I * dir p.1 ∧ |(disp p).im| ≤ b * delta p) ∧
      (∀ t : ℝ, |t| ≤ b → ∃ p ∈ W, (disp p).im = t * delta p) ∧
      ((∀ p ∈ W, 0 < delta p) ∨ (∀ p ∈ W, delta p = 0 ∧ disp p = 0)) := by
  obtain ⟨S,k,c,sub,per,rot⟩ := h.quarters
  letI : CompactSpace S := isCompact_iff_compactSpace.mp k
  letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp c
  let r := fun p : S => (⟨step p,rot p p.property⟩ : S)
  have hr : Continuous r :=
    ((continuous_snd.prodMk (continuous_swap.comp continuous_fst) : Continuous step).comp
      continuous_subtype_val).subtype_mk _
  by_cases yes : ∃ p ∈ S, delta p = 0 ∧ (disp p).im = 0
  · obtain ⟨p,hp,e,i⟩ := yes
    have d : disp p = 0 := Complex.ext (by rw [h.horizontal (sub hp),e]; simp) i
    refine ⟨{p},isCompact_singleton,isConnected_singleton,singleton_subset_iff.mpr (sub hp),
      ?_,fun t _ => ⟨p,rfl,by simp [d,e]⟩,.inr ?_⟩
    · intro a ha; rw [show a = p from ha]; exact ⟨per p hp,by simp [d,e]⟩
    · rintro _ rfl; exact ⟨e,d⟩
  have nz (p : S) (e : delta p = 0) : (disp p).im ≠ 0 :=
    fun i => yes ⟨p,p.property,e,i⟩
  obtain ⟨W,kw,cw,inside,all⟩ := Quarter.compact_slopes hr
    (delta_cont.comp continuous_subtype_val)
    ((Complex.continuous_im.comp disp_cont).comp continuous_subtype_val)
    (fun p => delta_step p) (fun p => by
      change (disp (step p)).im = -(disp p).im
      rw [disp_step,Complex.neg_im]) nz b hb
  refine ⟨Subtype.val '' W,kw.image continuous_subtype_val,
    cw.image _ continuous_subtype_val.continuousOn,?_,?_,?_,.inl ?_⟩
  · rintro _ ⟨p,_,rfl⟩; exact sub p.property
  · rintro _ ⟨p,hp,rfl⟩; exact ⟨per p p.property,(inside p hp).2⟩
  · intro t ht
    obtain ⟨p,hp,e⟩ := all t ht
    exact ⟨p,⟨p,hp,rfl⟩,e⟩
  · rintro _ ⟨p,hp,rfl⟩; exact (inside p hp).1

end SquarePeg.Bisector
