import SquarePeg.CubicalShared
import SquarePeg.RadialContact

/-!
# From a tagged system of equations to radial comparisons

Each tag identifies one interval of the other path. The two fields
can encode the two orderings of the references. This construction
works on the time parameters themselves. It does not identify all
points that have the same radius.
-/

noncomputable section
namespace SquarePeg.RadialPhase
open Set Filter Cubical CrossingMask
open scoped unitInterval Topology

variable {ι κ X Y : Type*}

/-- Geometric data to read from actual roots. The phase is only
required to be continuous on the roots of each particular tag. -/
structure Reading (A : Family ι κ) (u : I → X) (T : κ → Set Y)
    (d F : X → ℝ) (p E : Y → ℝ) (l r : ℝ) where
  point : TimeBox ι → Hit X Y
  first : ∀ z, (point z).first = u z.1
  cont : ∀ k, ContinuousOn (Hit.phase F E ∘ point) {z | A.field z = 0 ∧ A.tag z = k}
  geometry : ∀ z, A.field z = 0 → (point z).second ∈ T (A.tag z) ∧
    (point z).m ∈ Icc l r ∧ (point z).n ∈ Icc l r ∧
    d (point z).first + p (point z).second = (point z).m + (point z).n
  det : ∀ z, A.field z = 0 → ∃ c : ℝ, 1 ≤ c ∧
    A.score z = c * Real.sin (Hit.phase F E (point z)) - ((point z).n - (point z).m)

variable {A B : Family ι κ} {u : I → X} {T : κ → Set Y}
    {d F : X → ℝ} {p E : Y → ℝ} {l r : ℝ} {k : κ}

/-- One projected sign family. -/
structure Covers (u : I → X) (T : Set Y) (d F : X → ℝ) (p E : Y → ℝ)
    (l r : ℝ) (S : Set (Hit X Y)) : Prop where
  full : ∀ x ∈ range u, ∃ z ∈ S, z.first = x
  geom : ∀ z ∈ S, z.second ∈ T ∧ z.m ∈ Icc l r ∧ z.n ∈ Icc l r ∧
    d z.first + p z.second = z.m + z.n
  conn : IsConnected (Hit.phase F E '' S)

variable [Fintype ι]

private theorem project (a : Reading A u T d F p E l r)
    {U : Set (TimeBox ι)} (h : Crosses U)
    (hs : ∀ z ∈ U, A.field z = 0 ∧ A.tag z = k)
    {P : Hit X Y → Prop} (hp : ∀ z ∈ U, P (a.point z)) :
    ∃ S, Covers u (T k) d F p E l r S ∧ ∀ z ∈ S, P z := by
  obtain ⟨V,hv,-,hc,hfull⟩ := h
  have hv' : V ⊆ {z | A.field z = 0 ∧ A.tag z = k} := fun z hz => hs z (hv hz)
  refine ⟨a.point '' V,⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨x,hx⟩ := hfull t
    exact ⟨a.point (t,x),mem_image_of_mem _ hx,a.first _⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨he,ht⟩ := hs z (hv hz)
    rw [← ht]
    exact a.geometry z he
  · rw [image_image]
    exact hc.image _ ((a.cont k).mono hv')
  · rintro _ ⟨z,hz,rfl⟩
    exact hp z (hv hz)

private theorem project_negative (a : Reading A u T d F p E l r)
    (h : Crosses (A.negativeRoots k)) :
    ∃ S, Covers u (T k) d F p E l r S ∧ ∀ z ∈ S, Real.sin (Hit.phase F E z) ≤ z.error := by
  apply project a h (fun _ hz => ⟨hz.1,hz.2.1⟩)
  intro z hz
  obtain ⟨c,hc,he⟩ := a.det z hz.1
  have ht := hz.2.2
  rw [he] at ht
  unfold Hit.error
  by_contra! hn
  have hp := (abs_nonneg _).trans hn.le
  nlinarith [mul_le_mul_of_nonneg_right hc hp,le_abs_self ((a.point z).n-(a.point z).m)]

private theorem project_positive (a : Reading A u T d F p E l r)
    (h : Crosses (A.positiveRoots k)) :
    ∃ S, Covers u (T k) d F p E l r S ∧ ∀ z ∈ S, -Real.sin (Hit.phase F E z) ≤ z.error := by
  apply project a h (fun _ hz => ⟨hz.1,hz.2.1⟩)
  intro z hz
  obtain ⟨c,hc,he⟩ := a.det z hz.1
  have ht := hz.2.2
  rw [he] at ht
  unfold Hit.error
  by_contra! hn
  have hp := (abs_nonneg _).trans hn.le
  nlinarith [mul_le_mul_of_nonneg_right hc hp,neg_le_abs ((a.point z).n-(a.point z).m)]

/-- The two signs may occur in different orderings of the angular equations. -/
theorem corridor_of_crossings (a : Reading A u T d F p E l r) (b : Reading B u T d F p E l r)
    (pos : Crosses (A.positiveRoots k) ∨ Crosses (B.positiveRoots k))
    (neg : Crosses (A.negativeRoots k) ∨ Crosses (B.negativeRoots k)) :
    ∃ S R, Corridor (range u) (T k) d F p E l r S R := by
  obtain ⟨S,hS,h₁⟩ := neg.elim (project_negative a) (project_negative b)
  obtain ⟨R,hR,h₂⟩ := pos.elim (project_positive a) (project_positive b)
  exact ⟨S,R,hS.full,hR.full,fun z hz => hz.elim (hS.geom z) (hR.geom z),
    hS.conn,hR.conn,h₁,h₂⟩

variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Two orderings, with signs forced on longer intervals. The local
readings need only be provided over the interval being compared. -/
theorem remote_corridor (a : Reading A u T d F p E l r) (b : Reading B u T d F p E l r)
    (i : ι)
    (row : ∀ x, A.field (0,x) i = B.field (0,x) i)
    (tags : ∀ x, A.tag (0,x) = B.tag (0,x))
    (stable : ∀ x, A.field (0,x) i = 0 → ∀ᶠ y in 𝓝 x, A.tag (0,y) = A.tag (0,x))
    (C D : Family ι Unit)
    (ac : ∀ x, A.field (0,x) = C.field (0,x)) (as' : ∀ x, A.score (0,x) = C.score (0,x))
    (bd : ∀ x, B.field (0,x) = D.field (0,x)) (bs : ∀ x, B.score (0,x) = D.score (0,x))
    (ha : ∀ x, C.field (1,x) = 0 → 0 < C.score (1,x))
    (hb : ∀ x, D.field (1,x) = 0 → D.score (1,x) < 0) :
    ∃ k S R, Corridor (range u) (T k) d F p E l r S R := by
  obtain ⟨k,hp,hn⟩ := A.remote_signs B i row tags stable C D ac as' bd bs ha hb
  exact ⟨k,corridor_of_crossings a b hp hn⟩

end SquarePeg.RadialPhase
