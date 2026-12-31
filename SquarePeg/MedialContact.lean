import SquarePeg.AlignedIncidence
import Mathlib.Tactic.LinearCombination

/-!
# Nearest contacts and multiple-contact centers

A nearest contact maximizes an affine functional of the center after
subtracting the common quadratic term. This separates different contact
sets, bounds separated double contacts by graphs, and gives countability
of centers with at least three contacts. No smoothness of the set is used.
-/

noncomputable section
namespace SquarePeg.MedialContact
open Set
open scoped ComplexConjugate

variable {G : Set ℂ} {u v p q z : ℂ}

def Near (G : Set ℂ) (u p : ℂ) := p ∈ G ∧ ∀ q ∈ G, ‖p-u‖ ≤ ‖q-u‖

def dot (u v : ℂ) := (conj u * v).re

theorem dot_le (u v : ℂ) : |dot u v| ≤ ‖u‖*‖v‖ := by
  unfold dot
  simpa only [norm_mul,Complex.norm_conj] using Complex.abs_re_le_norm (conj u * v)

theorem dot_coords (u v : ℂ) : dot u v = u.re*v.re + u.im*v.im := by
  simp [dot,Complex.mul_re]

/-- The two nearest inequalities already order all projections. -/
theorem ordered (a : Near G u p) (b : Near G v q) : 0 ≤ dot (v-u) (q-p) := by
  have h := mul_self_le_mul_self (norm_nonneg _) (a.2 q b.1)
  have j := mul_self_le_mul_self (norm_nonneg _) (b.2 p a.1)
  simp only [← sq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at h j
  simp only [dot_coords,Complex.sub_re,Complex.sub_im]
  linear_combination h/2 + j/2

/-- If the two active contacts at each of two centers lie in the
same pair of small patches, the displacement of centers is nearly
perpendicular to the vector between patch centers. -/
def Paired (G : Set ℂ) (p q : ℂ) (r : ℝ) (u : ℂ) :=
  (∃ a, Near G u a ∧ ‖a-p‖ ≤ r) ∧ (∃ b, Near G u b ∧ ‖b-q‖ ≤ r)

variable {r : ℝ}

private theorem half_estimate (a : Paired G p q r u) (b : Paired G p q r v) :
    -(‖v-u‖*(2*r)) ≤ dot (v-u) (q-p) := by
  obtain ⟨x,hx,dx⟩ := a.1
  obtain ⟨y,hy,dy⟩ := b.2
  have l := (abs_le.mp ((dot_le (v-u) (x-p)).trans
    (mul_le_mul_of_nonneg_left dx (norm_nonneg _)))).1
  have h := (abs_le.mp ((dot_le (v-u) (y-q)).trans
    (mul_le_mul_of_nonneg_left dy (norm_nonneg _)))).2
  have t := ordered hx hy
  have e : dot (v-u) (q-p) = dot (v-u) (y-x) + dot (v-u) (x-p) - dot (v-u) (y-q) := by
    simp only [dot_coords,Complex.sub_re,Complex.sub_im]
    ring
  linarith only [l,h,e,t]

theorem strip_estimate (a : Paired G p q r u) (b : Paired G p q r v) :
    |dot (v-u) (q-p)| ≤ ‖v-u‖*(2*r) := by
  have h := half_estimate b a
  rw [norm_sub_rev,← neg_sub v u] at h
  simp only [dot,map_neg,neg_mul,Complex.neg_re] at h
  exact abs_le.mpr ⟨half_estimate a b,neg_le_neg_iff.mp h⟩

def along (p q u : ℂ) := (conj (q-p) * u).im

/-- One scalar coordinate parametrizes each paired patch, with
an explicit inverse Lipschitz bound when the patches are separated. -/
theorem graph (a : Paired G p q r u) (b : Paired G p q r v)
    (gap : 4*r ≤ ‖q-p‖) :
    ‖q-p‖ * ‖v-u‖ ≤ 2 * |along p q v - along p q u| := by
  let t := conj (q-p) * (v-u)
  have re : t.re = dot (v-u) (q-p) := by
    simp only [t,Complex.mul_re,Complex.conj_re,Complex.conj_im,dot_coords]
    ring
  have im : t.im = along p q v - along p q u := by
    simp only [t,mul_sub,Complex.sub_im,along]
  have e : ‖t‖ = ‖q-p‖ * ‖v-u‖ := by
    unfold t
    rw [norm_mul,Complex.norm_conj]
  have h : 2*|t.re| ≤ ‖t‖ := by
    rw [re,e]
    linarith only [strip_estimate a b,mul_le_mul_of_nonneg_right gap (norm_nonneg (v-u))]
  have h₁ : ‖t‖ ≤ |t.re| + |t.im| := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Complex.sq_norm,Complex.normSq_apply,add_sq,sq_abs,sq_abs]
    nlinarith only [mul_nonneg (abs_nonneg t.re) (abs_nonneg t.im)]
  rw [← e,← im]
  linarith

/-- Strict support in every direction. Only a triangle of contacts is
needed for a nonempty open set of witnesses. -/
def cell (G : Set ℂ) (u : ℂ) :=
  {x : ℂ | ∀ h : Circle, ∃ a, Near G u a ∧ 0 < dot (h : ℂ) (a-x)}

theorem open_cell (G : Set ℂ) (u : ℂ) : IsOpen (cell G u) := by
  let F := {w : ℂ × Circle | ∀ p, Near G u p → dot w.2 (p-w.1) ≤ 0}
  have cf : IsClosed F := by
    have e : F = ⋂ p, ⋂ (_ : Near G u p), {w : ℂ × Circle | dot w.2 (p-w.1) ≤ 0} := by
      ext x
      simp [F]
    rw [e]
    apply isClosed_iInter
    intro p
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    simp only [dot_coords, Complex.sub_re, Complex.sub_im]
    fun_prop
  have eq : cell G u = (Prod.fst '' F)ᶜ := by
    ext x
    simp [cell,F,Set.mem_image,not_forall]
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace F cf).isOpen_compl

theorem disjoint_cells (e : u ≠ v) : Disjoint (cell G u) (cell G v) := by
  apply Set.disjoint_left.mpr
  intro x a b
  let h := AlignedIncidence.bearing (v-u)
  have hv : (‖v-u‖ : ℂ) * (h : ℂ) = (v-u) := Complex.norm_mul_exp_arg_mul_I _
  obtain ⟨p,hp,tp⟩ := a h
  obtain ⟨q,hq,tq⟩ := b ⟨-(h : ℂ),mem_sphere_zero_iff_norm.mpr (by simp)⟩
  change 0 < dot (-(h : ℂ)) (q-x) at tq
  have j := ordered hp hq
  rw [← hv] at j
  have key : dot (h : ℂ) (q-p) < 0 := by
    simp only [dot_coords,Complex.sub_re,Complex.sub_im,Complex.neg_re,
      Complex.neg_im] at tp tq ⊢
    linarith
  unfold dot at j key
  rw [map_mul,Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul] at j
  exact not_le_of_gt (mul_neg_of_pos_of_neg (norm_pos_iff.mpr (sub_ne_zero.mpr e.symm)) key) j

private theorem opposite {f g : ℂ} (a : ‖f‖ = ‖g‖) (b : f.re = g.re)
    (ne : f ≠ g) : f.im = -g.im := by
  have h := congrArg (fun t : ℝ => t^2) a
  simp only [Complex.sq_norm,Complex.normSq_apply,b] at h
  have e : f.im^2 = g.im^2 := by nlinarith
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left (fun h => ne (Complex.ext b h))

private theorem at_most_two (h : Circle) (a : Near G u p) (b : Near G u q)
    (c : Near G u z) (eq : dot h (p-u) = dot h (q-u)) (ez : dot h (p-u) = dot h (z-u))
    (pq : p ≠ q) (pz : p ≠ z) : q = z := by
  let f := fun w => conj (h : ℂ)*(w-u)
  have inj : Function.Injective f := by
    intro x y xy
    have hn : conj (h : ℂ) ≠ 0 := by simp [Circle.coe_ne_zero]
    exact sub_left_injective (mul_left_cancel₀ hn xy)
  have rad (w) (hw : Near G u w) : ‖f p‖ = ‖f w‖ := by
    simp only [f,norm_mul,le_antisymm (a.2 w hw.1) (hw.2 p a.1)]
  have g := opposite (rad q b) eq (inj.ne pq)
  have l := opposite (rad z c) ez (inj.ne pz)
  exact inj (Complex.ext (eq.symm.trans ez) (neg_injective (g.symm.trans l)))

def Triple (G : Set ℂ) (u : ℂ) : Prop :=
  ∃ p q z, Near G u p ∧ Near G u q ∧ Near G u z ∧ p ≠ q ∧ p ≠ z ∧ q ≠ z

theorem centroid (t : Triple G u) : (cell G u).Nonempty := by
  obtain ⟨p,q,z,a,b,c,pq,pz,qz⟩ := t
  let x := (p+q+z)/3
  refine ⟨x,?_⟩
  intro h
  by_contra! bad
  have e : dot h (p-x) + dot h (q-x) + dot h (z-x) = 0 := by
    have eq : (p-x)+(q-x)+(z-x) = 0 := by unfold x; ring
    unfold dot
    rw [← Complex.add_re,← Complex.add_re,← mul_add,← mul_add,eq,mul_zero,Complex.zero_re]
  have ha := bad p a
  have hb := bad q b
  have hc := bad z c
  have fa : dot h (p-x) = 0 := by linarith
  have fb : dot h (q-x) = 0 := by linarith
  have fc : dot h (z-x) = 0 := by linarith
  apply qz (at_most_two h a b c _ _ pq pz) <;>
    simp only [dot_coords,Complex.sub_re,Complex.sub_im] at fa fb fc ⊢ <;> linarith

/-- Only countably many centers have at least three distinct closest
points. The proof works for any subset of the complex plane. -/
theorem countable_triple (G : Set ℂ) : {u | Triple G u}.Countable := by
  have h : {u | Triple G u}.PairwiseDisjoint (cell G) := by
    intro u _ v _ e
    exact disjoint_cells e
  exact h.countable_of_isOpen (fun u _ => open_cell G u) (fun _ t => centroid t)

def Separated (G : Set ℂ) (d : ℝ) (u : ℂ) : Prop :=
  ∃ p q, Near G u p ∧ Near G u q ∧ d ≤ ‖q-p‖

theorem finite_patches (cg : IsCompact G) {d : ℝ} (hd : 0 < d) :
    ∃ S : Set ℂ, S.Finite ∧ ∀ u, Separated G d u →
      ∃ p ∈ S, ∃ q ∈ S, d/2 ≤ ‖q-p‖ ∧ Paired G p q (d/8) u := by
  obtain ⟨S,_,fin,cov⟩ := cg.finite_cover_balls (by positivity : 0 < d/8)
  refine ⟨S,fin,?_⟩
  rintro u ⟨a,b,ha,hb,e⟩
  obtain ⟨p,hp,ap⟩ := Set.mem_iUnion₂.mp (cov ha.1)
  obtain ⟨q,hq,bq⟩ := Set.mem_iUnion₂.mp (cov hb.1)
  rw [Metric.mem_ball,dist_eq_norm] at ap bq
  refine ⟨p,hp,q,hq,?_,⟨a,ha,ap.le⟩,⟨b,hb,bq.le⟩⟩
  have h := norm_sub_le_norm_sub_add_norm_sub b q a
  have j := norm_sub_le_norm_sub_add_norm_sub q p a
  rw [norm_sub_rev p a] at j
  linarith

def spoke (u p : ℂ) (t : ℝ) := p+(t:ℂ)*(u-p)

theorem spoke_identity (u p q : ℂ) (t : ℝ) :
    ‖q-spoke u p t‖^2 - ‖p-spoke u p t‖^2 =
    (1-t)*‖q-p‖^2 + t*(‖q-u‖^2 - ‖p-u‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,spoke,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

theorem unique_spoke (a : Near G u p) {t : ℝ} (lo : 0 ≤ t) (hi : t < 1)
    (b : Near G (spoke u p t) q) : q = p := by
  by_contra e
  have h := mul_self_le_mul_self (norm_nonneg _) (a.2 q b.1)
  have j := mul_self_le_mul_self (norm_nonneg _) (b.2 p a.1)
  have i := mul_pos (sub_pos.mpr hi) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)))
  have k := mul_nonneg lo (sub_nonneg.mpr h)
  nlinarith only [spoke_identity u p q t,j,k,i]

theorem no_spoke (a : Near G u p) {t : ℝ} (lo : 0 ≤ t) (hi : t < 1) {d : ℝ}
    (hd : 0 < d) : ¬ Separated G d (spoke u p t) := by
  rintro ⟨x,y,hx,hy,le⟩
  rw [unique_spoke a lo hi hx,unique_spoke a lo hi hy,sub_self,norm_zero] at le
  exact not_le_of_gt hd le

theorem power (p q : ℂ) : ‖p-q‖^2 = ‖p‖^2+‖q‖^2-2*dot q p := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,dot_coords]
  ring

/-- At a contact shared with a sufficiently large disk the other
nearest marks of the small disk are close on its own scale if
the two normals are close. -/
theorem tangent_bound {m n : ℂ} {R : ℝ}
    (pr : 0 < r) (hr : 2*r ≤ R)
    (large : Near G (z+(R:ℂ)*m) z)
    (small : Near G (z+(r:ℂ)*n) z) (contact : Near G (z+(r:ℂ)*n) p) :
    ‖p-z‖ ≤ 4*r*‖n-m‖ := by
  have l := mul_self_le_mul_self (norm_nonneg _) (large.2 p contact.1)
  have c := le_antisymm (contact.2 z small.1) (small.2 p contact.1)
  have e := congrArg (fun t : ℝ => t^2) c
  simp only [← sq,← sub_sub,sub_self,zero_sub,norm_neg] at l e
  rw [power] at e
  rw [power] at l
  have dn (t : ℝ) (v : ℂ) : dot ((t:ℂ)*v) (p-z) = t*dot v (p-z) := by
    unfold dot
    rw [map_mul,Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul]
  rw [dn] at l e
  have hd : ‖p-z‖^2 = 2*r*dot n (p-z) := by linarith
  have h₁ : 4*r*dot m (p-z) ≤ ‖p-z‖^2 := by
    rcases le_total (dot m (p-z)) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (sq_nonneg _)
    nlinarith only [l,mul_le_mul_of_nonneg_right hr h]
  by_cases eq : ‖p-z‖ = 0
  · rw [eq]; positivity
  have diff : dot (n-m) (p-z) = dot n (p-z) - dot m (p-z) := by
    unfold dot
    rw [map_sub,sub_mul,Complex.sub_re]
  have d := (abs_le.mp (dot_le (n-m) (p-z))).2
  rw [diff] at d
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm eq))
  nlinarith only [hd,h₁,mul_le_mul_of_nonneg_left d pr.le]

/-- Width near a wide pair of contacts. For k = 1 + √2 this gives
a strict squared diameter bound of (2 + 2√2) times the squared radius. -/
theorem wide_pair {k : ℝ} (hk : 1 < k) (hr : 0 < r)
    (hp : ‖p‖ = r) (hq : ‖q‖ = r) (wide : k*‖p+q‖ ≤ 2*r)
    (far : k*r < ‖z‖) :
    (k^2-1)*r^2 < ‖z-p‖^2 ∨ (k^2-1)*r^2 < ‖z-q‖^2 := by
  have kr := mul_lt_mul_of_pos_right hk hr
  have pk : 0 < k := by linarith
  have bound : ‖p+q‖ < 2*(k*r) := by
    have h := mul_le_mul_of_nonneg_right hk.le (norm_nonneg (p+q))
    linarith
  have h₀ := mul_lt_mul_of_pos_right far
    (sub_pos.mpr (show ‖p+q‖ < ‖z‖ + k*r by linarith))
  have h₁ := mul_le_mul_of_nonneg_left wide hr.le
  have d := (abs_le.mp (dot_le z (p+q))).2
  rw [show dot z (p+q) = dot z p + dot z q by simp only [dot,mul_add,Complex.add_re]] at d
  rw [norm_sub_rev z p,norm_sub_rev z q,power,power q,hp,hq]
  by_contra! small
  nlinarith only [small.1,small.2,h₀,h₁,d]


end SquarePeg.MedialContact
end
