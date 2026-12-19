import SquarePeg.RunRoute
import SquarePeg.WeakSigns

/-! An essential contact family forces strict radial retreat at an exact scale. -/
namespace SquarePeg.Run
open Set Filter Topology Real RelativePhase SidePasting
open scoped unitInterval

/-- Topological input on the chosen chart. On every comparison, label its
zeros by a compact contact space. The encounters with K correspond to a
compact union of components, every clopen neighborhood of which supports
a localized nonzero turn. -/
def Supported {X : Type*} [MetricSpace X] (S : Set X) (D K : Set Plane)
    (p q : Plane) (f : Plane → ℝ) : Prop :=
  ∀ α : I → Plane, Continuous α → α 0 = p → α 1 = q → (∀ t, α t ∈ D) →
    ∃ j : {t : I | f (α t) = 0} → X, Continuous j ∧
      α ⁻¹' K = Subtype.val '' (j ⁻¹' S) ∧
      ∀ W : Set X, IsClopen W → S ⊆ W →
        ∃ w : I → ℝ, Continuous w ∧ w 0 = 0 ∧ w 1 = 0 ∧
          (∀ t, f (α t) = 0 → ∃ n : ℤ, w t = n) ∧
          (∀ t : {t : I | f (α t) = 0}, j t ∉ W → w t = 0) ∧
          Essential {0,1} (fun t => Circle.exp (2*π*takePos (f ∘ α) w t))

variable {D K L : Set Plane} {p q : Plane} {d : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Earlier outside contacts. The opposite order uses reversed coordinates.
The level crossing and localized support are hypotheses. No first-contact
choice, monotonicity of the radius in the center, or regularity of the
contact set is used. -/
theorem exact_retreat
    {γ : ℝ → E} {ρ : E → ℝ} {F : Plane → E} {g : Plane → ℝ}
    (hc : Continuous γ) (hρ : Continuous ρ) (hf : Continuous F) (hg : Continuous g)
    {k : ℝ} (hk : 0 < k)
    (hr : ∀ z ∈ D, dist (F z) (γ z.2) = k * dist (γ z.1) (γ z.2))
    (ho : IsOpen D) (hK : IsClosed K)
    (hl : IsPreconnected L) (hp : p ∈ L) (hq : q ∈ L)
    (hd : 0 < d) (diag : ∀ b, g (b,b) = b)
    (hlev : ∀ z ∈ L, z.1 < z.2 ∧ gauge γ g z = d)
    (dom : ∀ z ∈ L, ∀ x ∈ Icc z.1 z.2, gauge γ g (x,z.2) = d → (x,z.2) ∈ D)
    (hits : ∀ z ∈ K, z ∈ D → gauge γ g z = d →
      g z < z.1 ∧ z.1 < z.2 ∧ F z = γ (g z) ∧
      F z ≠ γ z.2 ∧ dist (F z) (γ z.2) < dist (γ z.1) (γ z.2) ∧
      ∃ A, IsCompact A ∧ InjOn γ A ∧ g z ∈ A ∧ ∀ᶠ y in 𝓝 (F z), ρ y = 0 → y ∈ γ '' A)
    {S : Set X} (hs : IsCompact S) (sat : ∀ x ∈ S, connectedComponent x ⊆ S)
    (supp : Supported S D K p q (ρ ∘ F)) :
    ∃ z ∈ K, z ∈ D ∧ gauge γ g z = d ∧
      ∀ N ∈ 𝓝 (g z,z.1), ∃ u v, (u,v) ∈ N ∧ (u = g z ∨ v = z.1) ∧ u < v ∧ v < z.2 ∧
        radius γ u z.2 z.2 = d ∧ k⁻¹ * dist (γ u) (γ z.2) < dist (γ v) (γ z.2) := by
  have route := reroute ho hK (continuous_gauge hc hg) hl hp hq
    (d := d) (fun z h => ⟨(hlev z h).1,(hlev z h).2,
      by rw [gauge_diag γ (diag _)]; exact hd.ne⟩) dom
    (fun z h m e => by
      obtain ⟨h₁,h₂,he,_,hlt,_⟩ := hits z h m e
      rw [he] at hlt
      exact ⟨fun b => radius γ (g z) b b, gauge_horizontal hc hg h₁ h₂ hlt⟩)
  by_contra hn
  have hem (z) (h : z ∈ K) (m : z ∈ D) (e : gauge γ g z = d) :
      IsLocalMin (fun t => dist (γ t) (γ z.2)) (g z) ∧
      IsLocalMax (fun t => dist (γ t) (γ z.2)) z.1 := by
    by_contra bad
    obtain ⟨h₁,h₂,he,_,hlt,_⟩ := hits z h m e
    rw [he] at hlt
    have heq : dist (γ z.1) (γ z.2) = k⁻¹ * dist (γ (g z)) (γ z.2) := by
      rw [← he,hr z m,inv_mul_cancel_left₀ hk.ne']
    have hrad : radius γ (g z) z.2 z.2 = d := (gauge_early γ h₁.le h₂.le).symm.trans e
    apply hn
    refine ⟨z,h,m,e,?_⟩
    intro N hN
    have hn' : N ∩ {x : Plane | x.1 < x.2 ∧ x.2 < z.2} ∈ 𝓝 (g z,z.1) :=
      inter_mem hN (((isOpen_lt continuous_fst continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨h₁,h₂⟩)
    obtain ⟨u,v,hu,he',_,_,hd',hv⟩ := strict_retreat hc (inv_pos.mpr hk)
      ⟨(min_le_left ..).trans_lt h₁,h₂.trans_le (le_max_right ..)⟩ hlt heq bad hn'
    exact ⟨u,v,hu.1,he',hu.2.1,hu.2.2,hd'.trans hrad,hv⟩
  obtain ⟨α,s,ca,h₀,h₁,hD,hsg⟩ := route.signed_path hc hρ hf hk hr
    (fun z h m e => by
      obtain ⟨_,_,he,hne,_,A,ha,hi,hmem,hz⟩ := hits z h m e
      exact ⟨A,ha,hi,hne,hz,(hem z h m e).2,g z,hmem,he,(hem z h m e).1⟩)
  obtain ⟨j,cj,hj,hW⟩ := supp α ca h₀ h₁ hD
  obtain ⟨W,cw,sw,kill⟩ := weak_isolation ((hρ.comp hf).comp ca) cj hs sat hj s hsg
  obtain ⟨w,ct,wt,wo,wi,wz,we⟩ := hW W cw sw
  exact kill w ct wt wo wi wz we

end SquarePeg.Run
