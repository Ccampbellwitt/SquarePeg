import SquarePeg.ClipWindow

/-!
# Keeping the horizontal slides inside the genuine strip

The cutoff for slides is the minimum actual chord on the compact
filling. It may depend on the filling, and no rate is required.
-/
noncomputable section
namespace SquarePeg.Run
open SidePasting Set Filter Topology Real

def lengthAt (γ : ℝ → ℂ) (z : Plane) := dist (γ z.1) (γ z.2)

variable {γ : ℝ → ℂ} {ρ : ℂ → ℝ} {F : Plane → ℂ} {g Q : Plane → ℝ}
    {j : Plane → ℤ} {K B : Set Plane} {p q : Plane}

theorem length_cont (h : Continuous γ) : Continuous (lengthAt γ) :=
  (h.comp continuous_fst).dist (h.comp continuous_snd)

theorem buffer (h : Continuous γ) (ne : ∀ z ∈ band 1, γ z.1 ≠ γ z.2)
    (s : B ⊆ band 1) (c : IsCompact B) (m : B.Nonempty) :
    ∃ l > 0, (∀ z ∈ B, l ≤ lengthAt γ z) ∧
      ∃ C ⊆ band 1, IsCompact C ∧ B ⊆ C ∧
        ∀ z ∈ B, ∀ x ∈ Icc z.1 z.2, l ≤ lengthAt γ (x,z.2) → (x,z.2) ∈ C := by
  obtain ⟨u,hu,t⟩ := c.exists_isMinOn m (length_cont h).continuousOn
  let l := lengthAt γ u
  have pl : 0 < l := dist_pos.mpr (ne _ (s hu))
  obtain ⟨A,sa,ca,e⟩ := slide_compact ((length_cont h).min (continuous_const (y := l)))
    (fun x => by simp [lengthAt,pl.le]) (Diagonal.slide 1) s c pl
  exact ⟨l,pl,fun _ hz => t hz,B ∪ A,union_subset s sa,c.union ca,subset_union_left,
    fun z hz x hx m => Or.inr (e z hz x hx (min_eq_right m))⟩

def Stationary (γ : ℝ → ℂ) (g : Plane → ℝ) (z : Plane) :=
  IsLocalMin (fun t => dist (γ t) (γ z.2)) (g z) ∧
  IsLocalMax (fun t => dist (γ t) (γ z.2)) z.1

def OnRow (Q : Plane → ℝ) (z : Plane) :=
  ∃ f : ℝ → ℝ, ∀ᶠ y in 𝓝 z, Q y = f y.2

theorem Stationary.row {z : Plane} (a : Stationary γ g z) (c : Continuous g)
    (s : z ∈ K)
    (scale : ∀ y ∈ K, dist (γ (g y)) (γ y.2) = (√2)⁻¹ * lengthAt γ y) :
    ∀ᶠ y in 𝓝 z, y ∈ K → y.2 = z.2 → lengthAt γ z ≤ lengthAt γ y := by
  have e := a.1
  change ∀ᶠ t in 𝓝 (g z), dist (γ (g z)) (γ z.2) ≤ dist (γ t) (γ z.2) at e
  filter_upwards [(c.tendsto z).eventually e] with y h
  intro m l
  apply le_of_mul_le_mul_left _ Diagonal.scale.1
  rw [← scale z s,← scale y m,l]
  exact h

theorem equal_above (v : Window (ρ ∘ F) j p q) (ξ : v.Z)
    (h : Continuous γ) (ch : Continuous ρ) (cf : Continuous F) (cg : Continuous g)
    (scale : ∀ z, dist (F z) (γ z.2) = (√2)⁻¹ * lengthAt γ z)
    (chart : ∀ x, ∃ S, IsCompact S ∧ InjOn γ S ∧ x ∈ S ∧
      ∀ᶠ y in 𝓝 (γ x), ρ y = 0 → y ∈ γ '' S)
    (hit : ∀ z ∈ v.part ξ, F z = γ (g z) ∧ F z ≠ γ z.2)
    (cq : Continuous Q) {E : Set Plane} (off : ∀ z ∈ E, Q z = 0 → z ∉ v.part ξ)
    {l : ℝ} (pl : 0 < l) (b : B ⊆ band 1) (low : ∀ z ∈ B, l ≤ lengthAt γ z)
    (slide : ∀ z ∈ B, ∀ x ∈ Icc z.1 z.2, l ≤ lengthAt γ (x,z.2) → (x,z.2) ∈ interior v.D)
    (row : ∀ z ∈ v.part ξ, Q z = 0 → OnRow Q z)
    (bad : ∀ z ∈ v.part ξ, Q z = 0 → Stationary γ g z) :
    v.EqualOn ξ Q E B := by
  intro L s c lev x y ex mx ey my
  have ready : L ⊆ Ready (interior v.D) (v.part ξ) Q 0 := by
    intro z m
    refine ready_above isOpen_interior (v.part_compact ξ).isClosed cq (length_cont h)
      (sub_pos.mp (b (s m)).1) (lev _ m) (low _ (s m))
      (by intro _ t; simp [lengthAt,not_le.mpr pl] at t)
      (fun _ a _ k => slide _ (s m) _ a k) ?_
    intro t ht _ e
    obtain ⟨f,u⟩ := row t ht e
    exact ⟨f,u.and ((bad t ht e).row cg ht (fun z hz => (hit z hz).1 ▸ scale z))⟩
  have rt := route_of_ready c mx my lev ready
  obtain ⟨α,sg,ca,sx,sy,u,l⟩ := rt.signed_path h ch cf Diagonal.scale.1
    (fun z _ => scale z) (fun z hz _ e => by
      obtain ⟨eq,ne⟩ := hit _ hz
      obtain ⟨S,cp,i,m,u⟩ := chart (g z)
      rw [← eq] at u
      exact ⟨S,cp,i,ne,u,(bad z hz e).2,g z,m,eq,(bad z hz e).1⟩)
  exact v.weak_path (off _ ex (lev _ mx)) (off _ ey (lev _ my)) ca sx sy
    (fun t => interior_subset (u t)) sg l

end SquarePeg.Run
