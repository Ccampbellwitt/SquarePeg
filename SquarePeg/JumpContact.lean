import SquarePeg.JumpChart

/-!
# A single connected set of predicted contacts

Read the relative argument of the same predicted point on its
two closed sectors. The sign σ exchanges the two choices of anchor.
-/
noncomputable section
namespace SquarePeg.SidePasting.Sectors
open Set

variable {γ : ℝ → ℂ} (a : Sectors γ) {σ : ℝ} {T X : Type*}
  [MetricSpace T] [MetricSpace X] {s t : T} {p q : X} {δ : ℝ}
  {u v z : T × X → ℂ}

def short (a : Sectors γ) (σ δ : ℝ) (U V : ℂ) : Prop :=
  (σ = 1 → 1-δ < gap a.k U V) ∧ (σ = -1 → gap a.k U V < δ)

theorem reading (d : 0 < δ) (b : δ < 1/2)
    (cu : Continuous u) (cv : Continuous v) (cz : Continuous z)
    (h : ∀ y, Shot γ σ (u y) (v y) (z y))
    (hb : ∀ x, a.short σ δ (u (s,x)) (v (s,x)))
    (cl : ∀ x, a.ρ (z (s,x)) ≤ 0 →
      ∃ j : ℤ, |a.exterior σ (u (s,x)) (v (s,x)) (z (s,x))-j| < δ) :
    Reading (fun y => a.ρ (z y)) (fun y => a.exterior σ (u y) (v y) (z y))
      (fun y => a.interior σ (u y) (v y) (z y)) s δ := by
  refine ⟨d,b,a.cr.comp cz,?_,?_,fun y => a.integral (h y),fun y => a.apart (h y),cl,?_⟩
  · have zv : ContinuousOn (fun y => a.k.χ (z y) (u y)) {y | a.ρ (z y) ≤ 0} :=
      a.k.cont.comp (cz.prodMk cu).continuousOn
        (fun y hy => ⟨a.outside _ hy,(h y).atX,(h y).zx⟩)
    have vu : Continuous (fun y => a.k.χ (v y) (u y)) :=
      a.k.cont.comp_continuous (cv.prodMk cu)
        (fun y => ⟨a.on_curve (h y).atY,(h y).atX,(h y).xy.symm⟩)
    exact (continuousOn_const.mul (zv.sub vu.continuousOn)).add continuousOn_const
  · have uz : ContinuousOn (fun y => a.ψ (u y) (z y)) {y | 0 ≤ a.ρ (z y)} :=
      a.cont.comp (cu.prodMk cz).continuousOn
        (fun y hy => ⟨(h y).atX,hy,(h y).zx.symm⟩)
    have uv : Continuous (fun y => a.k.χ (u y) (v y)) :=
      a.k.cont.comp_continuous (cu.prodMk cv)
        (fun y => ⟨a.on_curve (h y).atX,(h y).atY,(h y).xy⟩)
    exact (continuousOn_const.mul (uz.sub uv.continuousOn)).add continuousOn_const
  intro x hx
  have e := h (s,x)
  rw [a.diff e hx]
  obtain ⟨l,r⟩ := a.positive _ e.atX _ e.atY e.xy
  obtain ⟨w,k⟩ := a.positive _ e.atX _ ((a.boundary _).mp hx) e.zx.symm
  rcases e.sign with f|f
  · rw [f]
    constructor <;> linarith [(hb x).1 f]
  rw [f]
  constructor <;> linarith [(hb x).2 f]

/-- The positive difference records the order on the whole selected component. -/
def separation (a : Sectors γ) (σ : ℝ) (U V Z : ℂ) :=
  σ*(gap a.k U V - gap a.k U Z)

variable [CompactSpace T] [CompactSpace X] [ConnectedSpace T] [ConnectedSpace X]

theorem contacts (d : 0 < δ) (b : δ < 1/2)
    (cu : Continuous u) (cv : Continuous v) (cz : Continuous z)
    (h : ∀ y, Shot γ σ (u y) (v y) (z y))
    (hb : ∀ x, a.short σ δ (u (s,x)) (v (s,x)))
    (cl : ∀ x, a.ρ (z (s,x)) ≤ 0 →
      ∃ j : ℤ, |a.exterior σ (u (s,x)) (v (s,x)) (z (s,x))-j| < δ)
    (rp : a.ρ (z (s,p)) < 0) (rq : a.ρ (z (s,q)) < 0)
    (fp : 1/2 < a.exterior σ (u (s,p)) (v (s,p)) (z (s,p)))
    (fq : a.exterior σ (u (s,q)) (v (s,q)) (z (s,q)) < 1/2)
    (sides : ∀ r, ∀ x ∈ ({p,q} : Set X), a.ρ (z (r,x)) ≠ 0)
    (top : ∀ x, a.ρ (z (t,x)) ≠ 0) :
    ∃ S : Set (T × X), IsCompact S ∧ IsConnected S ∧
      (∀ y ∈ S, z y ∈ range γ ∧ a.interior σ (u y) (v y) (z y) = 0 ∧
        0 < a.separation σ (u y) (v y) (z y)) ∧
      (∃ x, (s,x) ∈ S ∧ 1-δ < a.separation σ (u (s,x)) (v (s,x)) (z (s,x))) ∧
      (∃ x, (s,x) ∈ S ∧ a.separation σ (u (s,x)) (v (s,x)) (z (s,x)) < δ) ∧
      Icc δ (1-δ) ⊆ (fun y => a.separation σ (u y) (v y) (z y)) '' S := by
  obtain ⟨S,cs,cn,all,⟨x,hx,ex⟩,⟨w,hw,ew⟩,cover⟩ :=
    (a.reading d b cu cv cz h hb cl).crossing rp rq fp fq sides top
  have eq (y) (hy : y ∈ S) :
      a.separation σ (u y) (v y) (z y) = a.exterior σ (u y) (v y) (z y) := by
    rw [separation,← a.diff (h y) (all y hy).1,(all y hy).2.1,sub_zero]
  refine ⟨S,cs,cn,?_,⟨x,hx,by rwa [eq _ hx]⟩,⟨w,hw,by rwa [eq _ hw]⟩,?_⟩
  · intro y hy
    exact ⟨(a.boundary _).mp (all y hy).1,(all y hy).2.1,by
      rw [eq _ hy]
      exact (all y hy).2.2⟩
  exact cover.trans (image_congr (fun y hy => (eq y hy).symm)).subset

end SquarePeg.SidePasting.Sectors
