import SquarePeg.PairedDepthsGridIndex

/-!
# A suspension on constant-sum depth cuts

Let a+b=R and translate the outer marks by u h and the inner
marks by -(1-u) h. At a scalar root h is the convex combination
of both height sums. Even when inner marks cross zero, h ≤ 2R
and u h ≤ R. Thus a single closed box works for the transfer.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

def suspended (f g : ℝ → ℝ) (a b h u : ℝ) :=
  h - ((1-u)*(f (a+u*h)+g (b+u*h)) +
    u*(f (a+u*h-h)+g (b+u*h-h)))

variable {f g : ℝ → ℝ} {a b h u R : ℝ}

theorem cone_upper (hf : InCone f) (an : 0 ≤ a) : f a ≤ a := by
  rcases an.eq_or_lt with e|p
  · rw [← e,hf.1 _ le_rfl]
  exact (hf.2 _ p).2.le

theorem truncated_arm (hf : InCone f) (hg : InCone g) (an : 0 ≤ a) (bn : 0 ≤ b)
    {d : ℝ} (dn : 0 ≤ d) :
    f (a-d)+g (b-d) ≤ max (a+b-d) 0 := by
  rcases le_or_gt (a-d) 0 with l|l <;> rcases le_or_gt (b-d) 0 with m|m
  · rw [hf.1 _ l,hg.1 _ m,add_zero]
    exact le_max_right _ _
  · rw [hf.1 _ l]
    exact (show 0 + g (b-d) ≤ a+b-d by linarith only [(hg.2 _ m).2,an]).trans (le_max_left _ _)
  · rw [hg.1 _ m]
    exact (show f (a-d) + 0 ≤ a+b-d by linarith only [(hf.2 _ l).2,bn]).trans (le_max_left _ _)
  exact (show f (a-d)+g (b-d) ≤ a+b-d by
    linarith only [(hf.2 _ l).2,(hg.2 _ m).2,dn]).trans (le_max_left _ _)

theorem interpolation_bound (rn : 0 ≤ R) (hn : 0 ≤ h) (hu : u ∈ Icc (0:ℝ) 1)
    (le : h ≤ (1-u)*(R+2*u*h)+u*max (R-(1-u)*h) 0) :
    h ≤ 2*R ∧ u*h ≤ R := by
  have mid : u*(1-u) ≤ 1/4 := by nlinarith only [sq_nonneg (u-1/2)]
  have p := mul_le_mul_of_nonneg_right mid hn
  rcases le_total 0 (R-(1-u)*h) with small|large
  · rw [max_eq_left small] at le
    exact ⟨by linarith only [le,p,hn],
      by linarith only [le,mul_nonneg (sq_nonneg (1-u)) hn]⟩
  rw [max_eq_right large] at le
  have lo : h ≤ 2*(1-u)*R := by linarith only [p,le]
  exact ⟨by linarith only [lo,mul_nonneg hu.1 rn],
    by linarith only [mul_le_mul_of_nonneg_left lo hu.1,
      mul_le_mul_of_nonneg_right mid rn,rn]⟩

theorem suspension_size (hf : InCone f) (hg : InCone g)
    (an : 0 ≤ a) (bn : 0 ≤ b) (hn : 0 ≤ h) (hu : u ∈ Icc (0:ℝ) 1)
    (le : suspended f g a b h u ≤ 0) : h ≤ 2*(a+b) ∧ u*h ≤ a+b := by
  have uh := mul_nonneg hu.1 hn
  have dn := sub_nonneg.mpr hu.2
  have first : f (a+u*h)+g (b+u*h) ≤ (a+b)+2*u*h := by
    linarith only [cone_upper hf (add_nonneg an uh),cone_upper hg (add_nonneg bn uh)]
  have second := truncated_arm hf hg an bn (mul_nonneg dn hn)
  rw [show a-(1-u)*h = a+u*h-h by ring,show b-(1-u)*h = b+u*h-h by ring] at second
  exact interpolation_bound (add_nonneg an bn) hn hu
    ((sub_nonpos.mp le).trans (add_le_add (mul_le_mul_of_nonneg_left first dn)
      (mul_le_mul_of_nonneg_left second hu.1)))

theorem above_height (hf : InCone f) (ap : 0 < a) (hb : b ≤ a) : f b < a := by
  rcases le_or_gt b 0 with n|p
  · rw [hf.1 b n]
    exact ap
  exact (hf.2 _ p).2.trans_le hb

theorem suspension_sides (hf : InCone f) (an : 0 ≤ a) (bn : 0 ≤ b)
    (rp : 0 < a+b) (hn : 0 ≤ h) (hu : u ∈ Icc (0:ℝ) 1) (bound : u*h ≤ a+b)
    (eq : leftChange f (a+u*h) (b+u*h) h = 0) : 0 < a ∧ 0 < b := by
  unfold leftChange at eq
  have hi : u*h ≤ h := mul_le_of_le_one_left hn hu.2
  constructor
  · rcases an.eq_or_lt with e|p
    · have x := above_height hf rp (show a+u*h ≤ a+b by linarith only [e,bound])
      linarith only [x,eq,e,nonnegative_height hf (a+u*h-h)]
    exact p
  rcases bn.eq_or_lt with e|p
  · have x := above_height hf rp (show a+u*h-h ≤ a+b by linarith only [e,hi])
    linarith only [x,eq,e,nonnegative_height hf (a+u*h)]
  exact p

theorem suspension_bottom (hf : InCone f) (hg : InCone g) (an : 0 ≤ a)
    (rp : 0 < a+b) (u : ℝ) : suspended f g a b 0 u < 0 := by
  have p : 0 < f a + g b := by
    rcases an.eq_or_lt with e|v
    · exact add_pos_of_nonneg_of_pos (nonnegative_height hf _) (hg.2 _ (by linarith)).1
    exact add_pos_of_pos_of_nonneg (hf.2 _ v).1 (nonnegative_height hg _)
  simp only [suspended,mul_zero,add_zero,sub_zero]
  linarith only [p]

theorem suspension_top (hf : InCone f) (hg : InCone g) (an : 0 ≤ a) (bn : 0 ≤ b)
    (rp : 0 < a+b) (hu : u ∈ Icc (0:ℝ) 1) :
    0 < suspended f g a b (3*(a+b)) u := by
  by_contra! le
  have j := (suspension_size hf hg an bn (by positivity) hu le).1
  linarith only [j,rp]

theorem suspension_zero {L : ℝ} (hf : InCone f) (hg : InCone g) (an : 0 ≤ a) (bn : 0 ≤ b)
    (rp : 0 < a+b) (sz : 2*(a+b) ≤ L) (hn : 0 ≤ h) (hu : u ∈ Icc (0:ℝ) 1)
    (nz : ∀ p ∈ chart L, outerVector f g p.1 p.2 ≠ 0)
    (eq : suspended f g a b h u = 0) :
    changes f g (a+u*h) (b+u*h) h ≠ 0 := by
  intro z
  have p := (suspension_size hf hg an bn hn hu eq.le).2
  have un := mul_nonneg hu.1 hn
  have mem : (a+u*h,b+u*h) ∈ chart L :=
    ⟨⟨add_nonneg an un,by dsimp; linarith only [sz,p,bn]⟩,
      ⟨add_nonneg bn un,by dsimp; linarith only [sz,p,an]⟩,by dsimp; linarith only [rp,un]⟩
  have l := congrArg Complex.re z
  have r := congrArg Complex.im z
  simp only [changes,coords_re,coords_im,Complex.zero_re,Complex.zero_im,
    leftChange,rightChange] at l r
  have e : f (a+u*h-h)+g (b+u*h-h) = f (a+u*h)+g (b+u*h) := by linarith only [l,r]
  unfold suspended at eq
  rw [e] at eq
  have hval : f (a+u*h)+g (b+u*h) = h := by linarith only [eq]
  apply nz _ mem
  change outerVector f g (a+u*h) (b+u*h) = 0
  rw [outerVector,hval,z]

end SquarePeg.ArcReturn.PairedDepths
end
