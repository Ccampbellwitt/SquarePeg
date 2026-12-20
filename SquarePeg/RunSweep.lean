import SquarePeg.RunSpan

/-! All late comparisons have both orders on the same connected union. -/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Run Test Exchange

variable {γ : ℝ → ℂ} {a : Sectors γ} {p q u v : Plane} {b δ : ℝ} {K : Set Plane}

/-- The half-gap length bound comes from the calibrated curve only. -/
def Floor (a : Sectors γ) (L : ℝ) :=
  ∀ z ∈ hits a, Test.G.span a z = 1/2 → L ≤ dist (γ z.1) (γ z.2)

theorem floor_exists (h : Calibrated a) : ∃ L > 0, Floor a L := by
  obtain ⟨L,l,f⟩ := h.half_floor
  exact ⟨L,l,fun z m e =>
    (f (target h m.1) ((a.boundary _).mp m.2) e).trans (Test.G.distance _ _)⟩

def Sweeps (a : Sectors γ) (b L : ℝ) (p q : Plane) (K : Set Plane) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∃ t > 0, ∀ u v : Plane,
    Links (r a) (band b) p u → Links (r a) (band b) q v →
    u ∈ band t → v ∈ band t → ∃ S ⊆ K, Test.G.Track a u v δ L S

theorem Crosses.sweeps (d : Crosses a b p q K) (s : Short a b) (h : Calibrated a)
    {L : ℝ} (f : Floor a L) : Sweeps a b L p q K := by
  intro δ hd db
  obtain ⟨ε,he,close⟩ := a.collar h.compact h.alpha_cont hd
  obtain ⟨t,ht,small⟩ := h.small he
  refine ⟨min b t,lt_min s.size ht,?_⟩
  intro u v l w hu hv
  obtain ⟨⟨x,⟨xk,xs⟩,gx⟩,⟨y,⟨yk,ys⟩,gy⟩⟩ := d.paired s h l w
    (band_mono (min_le_left ..) hu) (band_mono (min_le_left ..) hv)
  have near (z) (m : z ∈ K) (sz : z ∈ segment ℝ u v) :
      1-δ < Test.G.span a z ∨ Test.G.span a z < δ := by
    have k := d.sub m
    have g := target h k.1
    have st := band_mono (min_le_right ..) ((band_convex _).segment_subset hu hv sz)
    have e : Test.G.level a z - Test.G.inside a z = Test.G.span a z := a.diff g k.2
    rw [(d.label _ m).1,sub_zero] at e
    obtain ⟨n,hn⟩ := close g k.2.le ((Test.G.distance _ _).trans_lt (small _ st))
    change |Test.G.level a z - n| < δ at hn
    rw [e] at hn
    obtain ⟨hn₁,hn₂⟩ := abs_lt.mp hn
    rcases le_or_gt n 0 with neg|positive
    · have j : (n : ℝ) ≤ 0 := by exact_mod_cast neg
      exact Or.inr (by linarith)
    have j : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
    exact Or.inl (by linarith)
  have xh := (near x xk xs).resolve_right (by linarith)
  have yl := (near y yk ys).resolve_left (by linarith)
  obtain ⟨S,sk,cs,cn,xm,ym⟩ := stage d.chain xk yk
  have cov : Icc δ (1-δ) ⊆ Test.G.span a '' S :=
    (Icc_subset_Icc yl.le xh.le).trans (cn.isPreconnected.intermediate_value ym xm
      ((angle_data h).2.1.mono (sk.trans d.sub)))
  obtain ⟨z,hz,eq⟩ := cov (show (1/2:ℝ) ∈ Icc δ (1-δ) from ⟨db.le,by linarith⟩)
  refine ⟨S,sk,cs,cn,fun _ m => (d.sub (sk m)).1,
    fun z m => (a.boundary _).mp (d.sub (sk m)).2,fun z m => d.label z (sk m),?_,
    ⟨x,⟨xm,xs⟩,xh⟩,⟨y,⟨ym,ys⟩,yl⟩,cov,z,hz,eq,f z (d.sub (sk hz)) eq⟩
  exact d.side.imp (fun l z m => l z (sk m)) (fun u z m => u z (sk m))

end SquarePeg.SidePasting.Diagonal
