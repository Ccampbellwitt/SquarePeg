import SquarePeg.JumpCollar

/-!
# Filling a short comparison in the lifted parameter strip

The given connected set can be arbitrarily wild. Only the open
region containing it is used to construct the return path.
-/
noncomputable section
namespace SquarePeg.SidePasting
open Set
open scoped unitInterval

abbrev Plane := ℝ × ℝ

def band (b : ℝ) : Set Plane := {p | 0 < p.2-p.1 ∧ p.2-p.1 < b}

theorem band_open (b : ℝ) : IsOpen (band b) :=
  (isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
    (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)

theorem band_convex (b : ℝ) : Convex ℝ (band b) := by
  let f : Plane →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ
  exact (convex_halfSpace_gt f.isLinear 0).inter (convex_halfSpace_lt f.isLinear b)

theorem band_mono {r b : ℝ} (h : r ≤ b) : band r ⊆ band b :=
  fun _ h' => ⟨h'.1,h'.2.trans_le h⟩

/-- The bottom edge follows the straight segment and the other
three lie in the negative sector. -/
theorem disk {p q : Plane} {S : Set Plane} {R : Plane → ℝ}
    (c : Continuous R) (conn : IsPreconnected S) (sub : S ⊆ band 1)
    (neg : ∀ x ∈ S, R x < 0) (hp : p ∈ S) (hq : q ∈ S) :
    ∃ H : I × I → Plane, Continuous H ∧ (∀ x, H x ∈ band 1) ∧
      (∀ x, H (0,x) = Path.segment p q x) ∧
      (∀ t, ∀ x ∈ ({0,1} : Set I), R (H (t,x)) < 0) ∧ (∀ x, R (H (1,x)) < 0) := by
  let U := band 1 ∩ {x | R x < 0}
  have op : IsOpen U := (band_open 1).inter (isOpen_lt c continuous_const)
  have inc : S ⊆ U := fun x hx => ⟨sub hx,neg x hx⟩
  have kp := mem_connectedComponentIn (inc hp)
  have kq := conn.subset_connectedComponentIn hp inc hq
  have pc : IsPathConnected (connectedComponentIn U p) :=
    op.connectedComponentIn.isConnected_iff_isPathConnected.mp
      ⟨⟨p,kp⟩,isPreconnected_connectedComponentIn⟩
  have path := pc.joinedIn p kp q kq
  let f := path.somePath
  have im (x : I) : f x ∈ U := connectedComponentIn_subset U p (path.somePath_mem x)
  let g := Path.segment p q
  let H := fun y : I × I => g y.2 + (y.1 : ℝ) • (f y.2 - g y.2)
  have cg : Continuous (fun y : I × I => g y.2) := g.continuous.comp continuous_snd
  have ch : Continuous H :=
    cg.add ((continuous_subtype_val.comp continuous_fst).smul
      ((f.continuous.comp continuous_snd).sub cg))
  refine ⟨H,ch,?_,?_,?_,?_⟩
  · intro y
    apply (band_convex 1).add_smul_sub_mem _ (im y.2).1 y.1.property
    exact (band_convex 1).lineMap_mem (sub hp) (sub hq) y.2.property
  · intro x
    simp [H,g]
  · intro t x hx
    rcases hx with e|e
    · change x = 0 at e
      simpa [e,H] using neg _ hp
    change x = 1 at e
    simpa [e,H] using neg _ hq
  intro x
  simpa [H] using (im x).2

theorem fixed_sign {A : Type*} [TopologicalSpace A] {S : Set A}
    (cn : IsConnected S) {R : A → ℝ} (c : ContinuousOn R S)
    (away : ∀ x ∈ S, R x ≠ 0) : (∀ x ∈ S, R x < 0) ∨ (∀ x ∈ S, 0 < R x) := by
  by_contra! h
  obtain ⟨⟨y,hy,py⟩,⟨x,hx,nx⟩⟩ := h
  obtain ⟨z,hz,eq⟩ := cn.isPreconnected.intermediate_value hx hy c
    (show (0 : ℝ) ∈ Icc (R x) (R y) from ⟨nx,py⟩)
  exact away z hz eq

end SquarePeg.SidePasting
