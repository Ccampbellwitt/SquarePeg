import SquarePeg.RhombusSweep
import SquarePeg.BendBarrier

/-! # Distinguishing a local collapse from a global crossing

The degree comparisons and spiral certificates are separate from this file.
Here we check the sector exchange, crossing and clearance calculations.
-/

noncomputable section
namespace SquarePeg.CollapseJunction
open Set

def half (P X : ℂ) := 2*P-X
def err (X Y W u : ℂ) := Y-X-u*(W-X)
def shift (X Z W u : ℂ) := Z-W-u*(W-X)
def delta (X Y Z W : ℂ) : ℝ := ‖W-Y‖^2-‖Z-X‖^2

theorem reverse_base (P X W : ℂ) : half P X-half P W=W-X := by
  unfold half
  ring

theorem reverse_errors (P X Y Z W u : ℂ) :
    err (half P W) (half P Z) (half P X) (-u) = -shift X Z W u ∧
    shift (half P W) (half P Y) (half P X) (-u) = -err X Y W u := by
  unfold err shift half
  constructor <;> ring

theorem reverse_gap (P X Y Z W : ℂ) :
    delta (half P W) (half P Z) (half P Y) (half P X) = -delta X Y Z W := by
  unfold delta
  rw [reverse_base,reverse_base]
  ring

theorem reverse_twice (P X : ℂ) : half P (half P X)=X := by
  unfold half
  ring

theorem compose_centers (P Q X : ℂ) : half Q (half P X)=X+2*(Q-P) := by
  unfold half
  ring

theorem sector_swap {u : ℂ} (hu : ‖u‖=1) (a : u.re<0) (b : u.im<0) :
    ‖-u‖=1 ∧ 0<(-u).re ∧ 0<(-u).im := by
  simp [hu,a,b]

theorem centers {X Y Z W u : ℂ} (a : err X Y W u=0) (b : shift X Z W u=0) :
    W+Y=Z+X ∧ Z-Y=W-X := by
  unfold err at a
  unfold shift at b
  constructor
  · linear_combination a-b
  · linear_combination b-a

theorem four_sides {X Y Z W u : ℂ}
    (a : err X Y W u=0) (b : shift X Z W u=0) (hu : ‖u‖=1) :
    ‖Y-X‖=‖W-X‖ ∧ ‖Z-Y‖=‖W-X‖ ∧ ‖Z-W‖=‖W-X‖ := by
  have k := (centers a b).2
  unfold err at a
  unfold shift at b
  rw [sub_eq_zero.mp a,sub_eq_zero.mp b,k,norm_mul,hu,one_mul]
  exact ⟨rfl,rfl,rfl⟩

theorem vectors {X Y Z W u : ℂ} (a : err X Y W u=0) (b : shift X Z W u=0) :
    W-Y=(1-u)*(W-X) ∧ Z-X=(1+u)*(W-X) := by
  unfold err at a
  unfold shift at b
  constructor
  · linear_combination -a
  · linear_combination b

theorem normalized_gap (u : ℂ) : ‖1-u‖^2-‖1+u‖^2= -4*u.re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_im,Complex.sub_re,
    Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
  ring

theorem signed_gap {X Y Z W u : ℂ} (a : err X Y W u=0) (b : shift X Z W u=0) :
    delta X Y Z W= -4*u.re*‖W-X‖^2 := by
  obtain ⟨h,k⟩ := vectors a b
  unfold delta
  rw [h,k,norm_mul,norm_mul,mul_pow,mul_pow,← sub_mul,normalized_gap]

theorem imaginary_unit {u : ℂ} (hu : ‖u‖=1) (h : u.re=0) :
    u=Complex.I ∨ u= -Complex.I := by
  have e := congrArg (fun r : ℝ => r^2) hu
  simp [Complex.sq_norm,Complex.normSq_apply,h] at e
  rcases (show u.im=1 ∨ u.im= -1 by
    rcases le_total 0 u.im with p|p
    · left; nlinarith
    · right; nlinarith) with k|k
  · left; apply Complex.ext <;> simp [h,k]
  · right; apply Complex.ext <;> simp [h,k]

theorem square_here {X Y Z W u : ℂ} {G : Set ℂ}
    (hx : X∈G) (hy : Y∈G) (hz : Z∈G) (hw : W∈G)
    (a : err X Y W u=0) (b : shift X Z W u=0)
    (hu : ‖u‖=1) (base : W-X≠0) (h : u.re=0) : Exchange.HasCenteredSquare G := by
  obtain ⟨c,k⟩ := centers a b
  obtain ⟨j,l⟩ := vectors a b
  have hn : Z-X≠0 := by
    rw [l]
    refine mul_ne_zero ?_ base
    intro hh
    have := congrArg Complex.re hh
    simp [h] at this
  rcases imaginary_unit hu h with rfl|rfl
  · apply Exchange.square_of_centered_diagonals hx hw hz hy hn _ (by rw [add_comm Y,c])
    rw [← neg_sub W Y,j,l]
    linear_combination -(W-X)*Complex.I_sq
  · apply Exchange.square_of_centered_diagonals hx hy hz hw hn _ c
    rw [j,l]
    linear_combination (W-X)*Complex.I_sq


theorem no_bridge {K : Type*} [TopologicalSpace K] {S : Set K}
    {X Y Z W u : K → ℂ} {G : Set ℂ} (no : ¬Exchange.HasCenteredSquare G)
    (marks : ∀ j ∈ S, X j∈G ∧ Y j∈G ∧ Z j∈G ∧ W j∈G)
    (geom : ∀ j ∈ S, err (X j) (Y j) (W j) (u j)=0 ∧
      shift (X j) (Z j) (W j) (u j)=0 ∧ ‖u j‖=1 ∧ W j-X j≠0)
    (cont : ContinuousOn (fun j => (u j).re) S)
    {l r : K} (hl : l∈S) (hr : r∈S) (neg : (u l).re<0) (pos : 0<(u r).re) :
    ¬IsPreconnected S := by
  intro conn
  obtain ⟨j,hj,h⟩ := conn.intermediate_value hl hr cont
    (show (0:ℝ) ∈ Icc (u l).re (u r).re from ⟨neg.le,pos.le⟩)
  obtain ⟨hx,hy,hz,hw⟩ := marks j hj
  obtain ⟨a,b,c,d⟩ := geom j hj
  exact no (square_here hx hy hz hw a b c d h)

theorem rescale {X Y Z W u : ℂ} (a : err X Y W u=0) (b : shift X Z W u=0)
    (k : ℂ) : err (k*X) (k*Y) (k*W) u=0 ∧ shift (k*X) (k*Z) (k*W) u=0 ∧
    ‖k*W-k*X‖=‖k‖*‖W-X‖ := by
  unfold err at a ⊢
  unfold shift at b ⊢
  refine ⟨?_,?_,?_⟩
  · linear_combination k*a
  · linear_combination k*b
  · rw [← mul_sub,norm_mul]

theorem matched_scale {d L : ℝ} (hd : 0<d) (hL : 0<L) (le : L≤d) :
    0<L/d ∧ L/d≤1 ∧ L/d*d=L := by
  exact ⟨div_pos hL hd,(div_le_one hd).mpr le,div_mul_cancel₀ _ hd.ne'⟩

theorem spiral_floors {a b L : ℝ} (ha : 0≤a) (hb : 0≤b)
    (ha' : 1.214<a^2) (hb' : 0.085<b^2) (h : L≤1/4) : L<a ∧ L<b := by
  constructor <;> nlinarith

theorem spiral_gap {h l : ℝ} (hh : 1.071<h) (hl : l<0.899) :
    0.071<h-1 ∧ 0.101<1-l := by
  constructor <;> linarith

theorem monotone_exclusion {x y z w : ℝ} (h : x<y) (k : z<w) (c : x+z=y+w) :
    False := by linarith

theorem parity_transfer {p n a b : ℕ} (hp : (p+a)%2=1) (hn : (n+b)%2=0)
    (eq : a%2=b%2) : (p+n)%2=1 := by omega

theorem unmatched {a b : ℕ} (ha : a%2=1) (hb : b%2=0) : a%2≠b%2 := by omega

theorem clear_contact {a b t vv ww vw cv cw : ℝ}
    (ha : 0≤a) (hb : 0≤b) (sum : a+b=1) (ht : 0≤t) (le : t≤1)
    (v : 0<vv) (w : 0<ww) (acute : 0<vw)
    (dv : 2*cv≤vv) (dw : 2*cw≤ww) :
    ¬(a*vv+b*vw=t*cv ∧ a*vw+b*ww=t*cw) := by
  rintro ⟨hv,hw⟩
  exact BendBarrier.acute_misses_disk_segment ha hb sum ht le v w acute dv dw hv hw

theorem acute_observers {x y s : ℝ} (h : x^2+y^2=1)
    (hx : -1<x ∧ x<1) (hy : 0≤y) (hs : 0≤s) :
    0<(-x)*(1-x)+(y+s)^2 ∧ 0<(-(1+x))*(-x)+(y+s)^2 := by
  constructor <;> nlinarith [hx.1,hx.2,mul_nonneg hy hs,sq_nonneg s]

theorem chord_clearance {d a b L : ℝ} (u : d≤a) (v : d≤b) (h : a+b=L) :
    d≤L/2 := by linarith

theorem paired_reach {G : Type*} [MetricSpace G] {p y z : G} {L : ℝ}
    (h : dist y z=L) : L/2≤max (dist y p) (dist z p) := by
  have k := dist_triangle y p z
  rw [dist_comm p z] at k
  linarith [le_max_left (dist y p) (dist z p), le_max_right (dist y p) (dist z p)]

theorem disk_mouth {G : Type*} [MetricSpace G] {c x w : G} {r : ℝ}
    (a : dist x c=r) (b : dist w c=r) : dist x w≤2*r := by
  have h := dist_triangle x c w
  rw [dist_comm c w] at h
  linarith

theorem two_circle_hits {f : ℝ → ℝ} {a b c : ℝ}
    (h : Continuous f) (l : a<b) (r : b<c)
    (ha : 0<f a) (hb : f b<0) (hc : 0<f c) :
    ∃ s t, a<s ∧ s<b ∧ b<t ∧ t<c ∧ f s=0 ∧ f t=0 := by
  obtain ⟨s,hs,es⟩ := isPreconnected_Icc.intermediate_value
    (show b∈Icc a b from ⟨l.le,le_rfl⟩) (show a∈Icc a b from ⟨le_rfl,l.le⟩)
    h.continuousOn (show (0:ℝ)∈Icc (f b) (f a) from ⟨hb.le,ha.le⟩)
  obtain ⟨t,ht,et⟩ := isPreconnected_Icc.intermediate_value
    (show b∈Icc b c from ⟨le_rfl,r.le⟩) (show c∈Icc b c from ⟨r.le,le_rfl⟩)
    h.continuousOn (show (0:ℝ)∈Icc (f b) (f c) from ⟨hb.le,hc.le⟩)
  refine ⟨s,t,lt_of_le_of_ne hs.1 ?_,lt_of_le_of_ne hs.2 ?_,
    lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_,es,et⟩
  · intro k; rw [k] at ha; linarith
  · intro k; rw [k] at es; linarith
  · intro k; rw [k] at hb; linarith
  · intro k; rw [k] at et; linarith

end SquarePeg.CollapseJunction
end
