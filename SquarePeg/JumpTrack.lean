import SquarePeg.JumpRules

/-!
# From a connected avoiding family to a connected set of genuine triangles

The hypotheses are imposed on one curve, one chart, and one
connected subset of the lifted open strip. The length bound is
uniform even when the endpoints approach the diagonal.
-/
noncomputable section
namespace SquarePeg.SidePasting.Test
open Set Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} (j : Test)

def atPair (γ : ℝ → ℂ) (f : ℂ → ℂ → ℂ) (p : Plane) := f (γ p.1) (γ p.2)

def level (a : Sectors γ) (p : Plane) :=
  a.exterior j.sign (atPair γ j.X p) (atPair γ j.Y p) (atPair γ j.Z p)

def span (a : Sectors γ) (p : Plane) :=
  a.separation j.sign (atPair γ j.X p) (atPair γ j.Y p) (atPair γ j.Z p)

def inside (a : Sectors γ) (p : Plane) :=
  a.interior j.sign (atPair γ j.X p) (atPair γ j.Y p) (atPair γ j.Z p)

def exteriorOn (a : Sectors γ) (S : Set Plane) :=
  ∀ p ∈ S, a.ρ (atPair γ j.Z p) < 0

structure Track (a : Sectors γ) (p q : Plane) (δ r : ℝ) (K : Set Plane) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  ordered : K ⊆ band 1
  actual : ∀ x ∈ K, atPair γ j.Z x ∈ range γ
  label : ∀ x ∈ K, j.inside a x = 0 ∧ 0 < j.span a x
  side : (∀ x ∈ K, a.ρ (atPair γ j.W x) < 0) ∨ (∀ x ∈ K, 0 < a.ρ (atPair γ j.W x))
  high : ∃ x ∈ K ∩ segment ℝ p q, 1-δ < j.span a x
  low : ∃ x ∈ K ∩ segment ℝ p q, j.span a x < δ
  covers : Icc δ (1-δ) ⊆ j.span a '' K
  floor : ∃ x ∈ K, j.span a x = 1/2 ∧ r ≤ dist (γ x.1) (γ x.2)

theorem tracks (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ r > 0, ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ b > 0,
      ∀ (j : Test) {p q : Plane} {S : Set Plane}, IsPreconnected S → S ⊆ band 1 →
        j.exteriorOn a S → p ∈ S → q ∈ S → p ∈ band b → q ∈ band b →
        1/2 < j.level a p → j.level a q < 1/2 → ∃ K, j.Track a p q δ r K := by
  obtain ⟨r,hr,half⟩ := h.half_floor
  refine ⟨r,hr,?_⟩
  intro δ d b
  have d1 : δ ≤ 1 := by linarith
  obtain ⟨ε,he,close⟩ := a.collar h.compact h.alpha_cont d
  obtain ⟨t,ht,small⟩ := h.small he
  refine ⟨min δ t,lt_min d ht,?_⟩
  intro j p q S conn sub neg hp hq bp bq fp fq
  obtain ⟨cx,cy,cz,cw⟩ := j.continuous h.cont
  obtain ⟨H,ch,mem,bot,sides,top⟩ :=
    disk (R := fun x => a.ρ (atPair γ j.Z x)) (a.cr.comp cz) conn sub neg hp hq
  have e₀ : H (0,0) = p := (bot 0).trans (Path.segment p q).source
  have e₁ : H (0,1) = q := (bot 1).trans (Path.segment p q).target
  have ne (x) (hx : x ∈ band 1) := h.ne hx.1 hx.2
  have pred (x) (hx : x ∈ band 1) := j.shot (mem_range_self _) (mem_range_self _) (ne x hx)
  have bd (x : I) : H (0,x) ∈ band (min δ t) := by
    rw [bot]
    exact (band_convex _).lineMap_mem bp bq x.property
  have short (x : I) := j.short h d1 (band_mono (min_le_left _ _) (bd x))
  have ok (x : I) (hx : a.ρ (atPair γ j.Z (H (0,x))) ≤ 0) :
      ∃ n : ℤ, |j.level a (H (0,x))-n| < δ :=
    close (pred _ (mem _)) hx ((j.distance _ _).trans_lt
      (small _ (band_mono (min_le_right _ _) (bd x))))
  obtain ⟨L,cl,cn,main,⟨x,hx,hi⟩,⟨y,hy,lo⟩,cov⟩ :=
    a.contacts (u := atPair γ j.X ∘ H) (v := atPair γ j.Y ∘ H) (z := atPair γ j.Z ∘ H)
      (s := 0) (t := 1) (p := 0) (q := 1) d b
      (cx.comp ch) (cy.comp ch) (cz.comp ch) (fun y => pred _ (mem y)) short ok
      (by simpa only [Function.comp_apply,e₀] using neg _ hp)
      (by simpa only [Function.comp_apply,e₁] using neg _ hq)
      (by simpa only [Function.comp_apply,e₀] using fp)
      (by simpa only [Function.comp_apply,e₁] using fq)
      (fun u x hx => (sides u x hx).ne) (fun x => (top x).ne)
  have cm := cn.image H ch.continuousOn
  have ins : H '' L ⊆ band 1 := by rintro _ ⟨z,_,rfl⟩; exact mem z
  have act (z) (hz : z ∈ H '' L) : atPair γ j.Z z ∈ range γ := by
    obtain ⟨w,hw,rfl⟩ := hz
    exact (main _ hw).1
  have cov' : Icc δ (1-δ) ⊆ j.span a '' (H '' L) := by
    rw [image_image]
    exact cov
  have edge (w : I) : H (0,w) ∈ segment ℝ p q := by
    rw [bot,← Path.range_segment]
    exact mem_range_self _
  refine ⟨H '' L,cl.image ch,cm,ins,act,?_,?_,
    ⟨_,⟨⟨_,hx,rfl⟩,edge x⟩,hi⟩,⟨_,⟨⟨_,hy,rfl⟩,edge y⟩,lo⟩,cov',?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (main z hz).2
  · apply fixed_sign cm (a.cr.comp cw).continuousOn
    intro z hz e
    exact miss (j.square (mem_range_self _) (mem_range_self _) (ne z (ins hz))
      (act z hz) ((a.boundary _).mp e))
  obtain ⟨z,hz,eq⟩ := cov' (show (1/2:ℝ) ∈ Icc δ (1-δ) from ⟨b.le,by linarith⟩)
  exact ⟨z,hz,eq,(half (pred z (ins hz)) (act z hz) eq).trans (j.distance _ _)⟩

end SquarePeg.SidePasting.Test
