import SquarePeg.RunLevel

/-!
# One family with strict radial retreats at every small exact radius

The signed jump may be supported on only some of the actual
predictions. We require those with nonzero jump to be earlier
contacts. Only their local inverse charts must be injective.
-/
noncomputable section
namespace SquarePeg.Run
open Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {ρ : E → ℝ} {F : Plane → E} {g : Plane → ℝ}
    {T : Set Plane} {j : Plane → ℤ} {k : ℝ} {p q : Plane} {a b : ℝ}

structure Earlier (γ : ℝ → E) (ρ : E → ℝ) (F : Plane → E) (g : Plane → ℝ)
    (T : Set Plane) (j : Plane → ℤ) (k : ℝ) : Prop where
  curve : Continuous γ
  signed : Continuous ρ
  pred : Continuous F
  mark : Continuous g
  diag : ∀ x, g (x,x) = x
  op : IsOpen T
  convex : Convex ℝ T
  ord : ∀ z ∈ T, z.1 < z.2
  slide : ∀ z ∈ T, ∀ x ∈ Ico z.1 z.2, (x,z.2) ∈ T
  apart : ∀ z ∈ T, γ z.1 ≠ γ z.2
  scale : 0 < k ∧ k < 1
  ratio : ∀ z ∈ T, dist (F z) (γ z.2) = k * dist (γ z.1) (γ z.2)
  chart : ∀ x, ∃ A, IsCompact A ∧ InjOn γ A ∧ x ∈ A ∧
    ∀ᶠ y in 𝓝 (γ x), ρ y = 0 → y ∈ γ '' A
  local_charge : ContinuousOn j {z ∈ T | (ρ ∘ F) z = 0}
  early : ∀ z ∈ T, (ρ ∘ F) z = 0 → j z ≠ 0 → g z < z.1 ∧ F z = γ (g z)

/-- Keep the actual prediction separate from the nearby parameters
giving the strict inequality. The center and radius are unchanged. -/
def Retreat (γ : ℝ → E) (g : Plane → ℝ) (k d : ℝ) (z : Plane) : Prop :=
  radius γ (g z) z.2 z.2 = d ∧
    ∀ N ∈ 𝓝 (g z,z.1), ∃ u v, (u,v) ∈ N ∧ (u = g z ∨ v = z.1) ∧
      u < v ∧ v < z.2 ∧ radius γ u z.2 z.2 = d ∧
      k⁻¹ * dist (γ u) (γ z.2) < dist (γ v) (γ z.2)

def Many (γ : ℝ → E) (ρ : E → ℝ) (F : Plane → E) (g : Plane → ℝ)
    (T : Set Plane) (j : Plane → ℤ) (k : ℝ) : Prop :=
  ∃ K : ℕ → Set Plane, Monotone K ∧ (∀ n, IsCompact (K n) ∧ IsConnected (K n)) ∧
    IsConnected (⋃ n, K n) ∧
    (∀ z ∈ ⋃ n, K n, z ∈ T ∧ ρ (F z) = 0 ∧ j z ≠ 0 ∧ g z < z.1 ∧ F z = γ (g z)) ∧
    ∃ e > 0, ∀ d : ℝ, 0 < d → d < e → ∃ z ∈ ⋃ n, K n, Retreat γ g k d z

theorem Free.mono {r : Plane → ℝ} {A B : Set Plane} (h : Free r j A p q) (s : A ⊆ B) :
    Free r j B p q := by
  obtain ⟨S,sub,g⟩ := h
  exact ⟨S,sub.trans s,g⟩

namespace Earlier
variable (h : Earlier γ ρ F g T j k)
include h

omit [NormedSpace ℝ E] in
theorem positive (z) (hz : z ∈ T) : 0 < gauge γ g z := by
  have hb := gauge_bound h.curve g (h.ord z hz).le
  linarith [dist_pos.mpr (h.apart z hz)]

theorem one_level {w : Window (ρ ∘ F) j p q} (sub : w.D ⊆ T)
    {K : Set Plane} (c : w.carries K)
    {L : Set Plane} (s : L ⊆ T) (l : IsConnected L) {x y : Plane} (m : x ∈ L) (n : y ∈ L)
    (u : Free (ρ ∘ F) j w.D p x) (v : Free (ρ ∘ F) j w.D q y)
    {d : ℝ} (hd : 0 < d) (lev : ∀ z ∈ L, gauge γ g z = d)
    (dom : ∀ z ∈ L, ∀ t ∈ Icc z.1 z.2, gauge γ g (t,z.2) = d → (t,z.2) ∈ interior w.D) :
    ∃ z ∈ K, Retreat γ g k d z := by
  have fact := w.facts c
  obtain ⟨ξ,hξ,rfl⟩ := c
  have supp := w.supported hξ u v (interior_subset (s := w.D))
  obtain ⟨z,hz,_,e,good⟩ := exact_retreat h.curve h.signed h.pred h.mark h.scale.1
    (fun z m => h.ratio z (sub (interior_subset m)))
    isOpen_interior fact.1.isClosed l.isPreconnected m n hd h.diag
    (fun z m => ⟨h.ord z (s m),lev z m⟩) dom (fun z hz _ _ => by
      obtain ⟨a,b,f⟩ := fact.2.2 z hz
      have zt := sub a
      obtain ⟨lt,eq⟩ := h.early z zt b f
      have pos := dist_pos.mpr (h.apart z zt)
      refine ⟨lt,h.ord z zt,eq,dist_pos.mp ?_,?_,?_⟩
      · rw [h.ratio z zt]
        exact mul_pos h.scale.1 pos
      · rw [h.ratio z zt]
        exact mul_lt_of_lt_one_left pos h.scale.2
      rw [eq]
      exact h.chart _)
    isClosed_connectedComponent.isCompact
    (fun _ m => (connectedComponent_eq m).symm.subset) supp
  obtain ⟨a,b,f⟩ := fact.2.2 z hz
  exact ⟨z,hz,(gauge_early γ (h.early z (sub a) b f).1.le
    (h.ord z (sub a)).le).symm.trans e,good⟩

theorem all_scales (l : End (ρ ∘ F) j T p a) (u : End (ρ ∘ F) j T q b)
    (unit : ∀ w : Window (ρ ∘ F) j p q, w.D ⊆ T → w.test.weight.val univ ≠ 0) :
    Many γ ρ F g T j k := by
  have hp : p ∈ T := by obtain ⟨_,s,_,m,_⟩ := l; exact s m
  have hq : q ∈ T := by obtain ⟨_,s,_,m,_⟩ := u; exact s m
  have cr := h.signed.comp h.pred
  obtain ⟨V,sub,grow,cover⟩ := windows h.op h.convex hp hq cr h.local_charge
  obtain ⟨K,m,c,conn,hit⟩ := Window.nested V grow (unit _ (sub 0))
  have cq := continuous_gauge h.curve h.mark
  have diag (x) := gauge_diag γ (h.diag x)
  obtain ⟨e,he,big⟩ := big_join cq h.convex h.positive hp hq
  refine ⟨K,m,fun n => ⟨((V n).facts (c n)).1,((V n).facts (c n)).2.1⟩,conn,?_,e,he,?_⟩
  · intro z hz
    obtain ⟨n,zn⟩ := mem_iUnion.mp hz
    have t := sub n ((((V n).facts (c n)).2.2 z zn).1)
    exact ⟨t,(hit z hz).1,(hit z hz).2,h.early z t (hit z hz).1 (hit z hz).2⟩
  intro d hd de
  obtain ⟨L,s,cl,cn,lev,A,at',ca,x,hx,y,hy,fx,fy⟩ :=
    level h.op h.convex cr h.local_charge l u cq diag hd (fun t => de.trans_le (big t))
  obtain ⟨B,bt,cb,dom⟩ := slide_compact cq diag h.slide s cl hd
  obtain ⟨n,win⟩ := cover _ (union_subset at' bt) (ca.union cb)
  have aw : A ⊆ (V n).D := subset_union_left.trans (win.trans interior_subset)
  obtain ⟨z,hz,good⟩ := h.one_level (sub n) (c n) s cn hx hy (fx.mono aw) (fy.mono aw)
    hd lev (fun z m x r e => win (.inr (dom z m x r e)))
  exact ⟨z,mem_iUnion.mpr ⟨n,hz⟩,good⟩

end Earlier
end SquarePeg.Run
