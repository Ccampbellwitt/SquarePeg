import SquarePeg.RunGlobal

/-! Exact running radii on a family chosen by a larger comparison. -/
noncomputable section
namespace SquarePeg.Run
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {ρ : E → ℝ} {F : Plane → E} {g : Plane → ℝ}
    {T K : Set Plane} {j : Plane → ℤ} {k : ℝ} {p q : Plane} {a b : ℝ}

/-- A separate local component may be used at each scale. All are
contained in the specified global set. -/
theorem Earlier.captured (h : Earlier γ ρ F g T j k)
    (l : End (ρ ∘ F) j T p a) (u : End (ρ ∘ F) j T q b)
    (capt : Captures (ρ ∘ F) j p q T K) :
    ∃ e > 0, ∀ d : ℝ, 0 < d → d < e →
      ∃ z ∈ K, z ∈ T ∧ j z ≠ 0 ∧ g z < z.1 ∧ F z = γ (g z) ∧ Retreat γ g k d z := by
  have hp : p ∈ T := by obtain ⟨_,s,_,m,_⟩ := l; exact s m
  have hq : q ∈ T := by obtain ⟨_,s,_,m,_⟩ := u; exact s m
  have cq := continuous_gauge h.curve h.mark
  have diag (x) := gauge_diag γ (h.diag x)
  obtain ⟨e,he,big⟩ := big_join cq h.convex h.positive hp hq
  refine ⟨e,he,?_⟩
  intro d hd de
  obtain ⟨L,s,cl,cn,lev,A,at',ca,x,hx,y,hy,fx,fy⟩ :=
    level h.op h.convex (h.signed.comp h.pred) h.local_charge l u cq diag hd
      (fun t => de.trans_le (big t))
  obtain ⟨B,bt,cb,dom⟩ := slide_compact cq diag h.slide s cl hd
  obtain ⟨w,sub,win,M,inc,m⟩ := capt _ (union_subset at' bt) (ca.union cb)
  have aw : A ⊆ w.D := subset_union_left.trans (win.trans interior_subset)
  obtain ⟨z,hz,good⟩ := h.one_level sub m s cn hx hy (fx.mono aw) (fy.mono aw)
    hd lev (fun z e x r a => win (.inr (dom z e x r a)))
  obtain ⟨v,l,jz⟩ := (w.facts m).2.2 z hz
  exact ⟨z,inc hz,sub v,jz,(h.early z (sub v) l jz).1,(h.early z (sub v) l jz).2,good⟩

end SquarePeg.Run
