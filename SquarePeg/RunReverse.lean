import SquarePeg.RunLate

/-!
# Reversal at the later hit

Only the real parameter runs backward. The predicted plane point,
the signed distance and the original angular charts stay fixed.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test Filter Topology Real Run

variable {γ : ℝ → ℂ} {a : Sectors γ} (h : Calibrated a) {b : ℝ}

def backward (γ : ℝ → ℂ) (t : ℝ) := γ (-t)

include h

theorem back_chart (x : ℝ) :
    ∃ A, IsCompact A ∧ InjOn (backward γ) A ∧ x ∈ A ∧
      ∀ᶠ y in 𝓝 (backward γ x), a.ρ y = 0 → y ∈ backward γ '' A := by
  obtain ⟨A,c,i,m,f⟩ := h.local_chart (-x)
  refine ⟨(fun t => -t) '' A,c.image continuous_id.neg,?_,⟨-x,m,neg_neg _⟩,?_⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ e
    simp only [backward,neg_neg] at e
    rw [i hu hv e]
  filter_upwards [f] with y hy
  intro e
  obtain ⟨t,ht,rfl⟩ := hy e
  exact ⟨-t,⟨t,ht,rfl⟩,by simp [backward]⟩

omit h in
theorem reverse_ratio (z : Plane) :
    dist ((pred γ ∘ rev) z) (backward γ z.2) =
      (√2)⁻¹ * dist (backward γ z.1) (backward γ z.2) := by
  let U := γ (-z.2)
  let V := γ (-z.1)
  have e : dist ((pred γ ∘ rev) z) U = dist ((pred γ ∘ rev) z) V := by
    have r : (pred γ ∘ rev) z - U = -Complex.I * ((pred γ ∘ rev) z - V) := by
      change U+(1+Complex.I)*(V-U)/2-U = -Complex.I * (U+(1+Complex.I)*(V-U)/2-V)
      ring_nf
      simp [Complex.I_sq]
      ring
    rw [dist_eq_norm_sub,r,norm_mul,norm_neg,Complex.norm_I,one_mul,dist_eq_norm_sub]
  change dist ((pred γ ∘ rev) z) U = (√2)⁻¹ * dist V U
  rw [e,dist_comm V U]
  exact ratio γ (rev z)

theorem Short.reverse_setup (s : Short a b) :
    ∃ g, Earlier (backward γ) a.ρ (pred γ ∘ rev) g (band b)
      (complement a ∘ rev) (√2)⁻¹ := by
  have c : Continuous (backward γ) := h.cont.comp continuous_id.neg
  have n : ∀ {u v : ℝ}, 0 < v-u → v-u < 1 → backward γ u ≠ backward γ v := by
    intro u v m l
    exact (h.ne (u := -v) (v := -u) (by linarith) (by linarith)).symm
  have cp := (pred_cont h.cont).comp continuous_rev
  obtain ⟨g,cg,dg,good⟩ := Calibrated.extend_lower c n cp
    (fun x => pred_diag _ (-x))
  have bm {z} (m : z ∈ band b) : rev z ∈ band b := by
    change z ∈ rev ⁻¹' band b
    rwa [rev_band]
  refine ⟨g,c,a.cr,cp,cg,dg,band_open _,band_convex _,fun _ m => sub_pos.mp m.1,slide _,
    fun _ m => n m.1 (s.strip m).2,scale,fun z _ => reverse_ratio (γ := γ) z,back_chart h,
    (s.complementary h).comp continuous_rev.continuousOn (fun _ m => ⟨bm m.1,m.2⟩),?_⟩
  intro z m e j
  obtain ⟨_,l,u⟩ := s.late h (bm m) e j
  have f := (position h (s.strip (bm m)) e).1
  let t := z.1 - Test.G.span a (rev z)
  have eq : (pred γ ∘ rev) z = backward γ t := by
    unfold backward t
    rw [show -(z.1 - Test.G.span a (rev z)) = (rev z).2 + Test.G.span a (rev z) by
      rw [rev_snd]; ring]
    exact f
  have lt : t < z.1 := sub_lt_self _ l
  rw [good z t ⟨by unfold t; linarith,lt.le⟩ eq]
  exact ⟨lt,eq⟩

end SquarePeg.SidePasting.Diagonal
