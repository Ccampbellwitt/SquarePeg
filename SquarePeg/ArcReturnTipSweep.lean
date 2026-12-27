import SquarePeg.ArcReturnCrossing

/-! A sign-specific connected sweep, with a pair of possible limiting tips.
For the interior sign it retains both return marks. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped unitInterval Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def Good (γ : Circle → ℂ) (ρ : ℂ → ℝ) (inside dir : Bool) (p : MarkData) : Prop :=
  p.1.1 ∈ Ioo (0:ℝ) 1 ∧
  if inside then Returns γ ρ dir p.1.1 p.1.2 p.2
  else third (start γ p) (finish γ p) ∈ range γ ∧ ρ (fourth (start γ p) (finish γ p)) < 0

def SweepAt (γ : Circle → ℂ) (ρ : ℂ → ℝ) (inside : Bool) (h : ℝ) (u : Circle × Circle) :=
  ∃ (dir : Bool) (S : Set MarkData), IsCompact S ∧ IsConnected S ∧
    (∀ p ∈ S, Good γ ρ inside dir p) ∧
    (∃ t, ((h,u.1),t) ∈ S) ∧ (∃ t, ((1-h,u.2),t) ∈ S)

theorem signed_sweep (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (inside : Bool) {h : ℝ} (hp : 0 < h) (hh : h ≤ 1/2) :
    ∃ u, SweepAt γ ρ inside h u := by
  have hb : (1:ℝ)/2 ≤ 1-h := by linarith
  have bp : 1-h < 1 := by linarith
  have he := hh.trans hb
  let J := Icc h (1-h)
  haveI : ConnectedSpace J := isConnected_iff_connectedSpace.mp (isConnected_Icc he)
  have m : J ⊆ Ioo (0:ℝ) 1 := Icc_subset_Ioo hp bp
  let l : J := ⟨h,le_rfl,he⟩
  let r : J := ⟨1-h,he,le_rfl⟩
  cases inside
  · obtain ⟨T,ct,nt,hits,onto⟩ := exterior_band c inj cr bd miss wrap hp hh hb bp
    let f : J × Circle → MarkData := fun p => ((p.1.val,p.2),0,0)
    have cf : Continuous f :=
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const
    obtain ⟨u,hu⟩ := onto l
    obtain ⟨v,hv⟩ := onto r
    refine ⟨(u,v),false,f '' T,ct.image cf,nt.image _ cf.continuousOn,?_,
      ⟨(0,0),(l,u),hu,rfl⟩,⟨(0,0),(r,v),hv,rfl⟩⟩
    rintro _ ⟨p,hp',rfl⟩
    exact ⟨m p.1.property,hits p hp'⟩
  have nz (t : J) (z : Circle) :
      residual ρ (γ z) (γ (rot z t.val)) ≠ 0 := fun e =>
    miss (square_of_zero bd (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne z (m t.property))) e)
  let mid : J := ⟨1/2,hh,hb⟩
  obtain ⟨dir,T,ct,nt,hits,onto⟩ := side_sweep c cr pos bd Subtype.val
    continuous_subtype_val nz mid wrap
  let f : (J × Circle) × I × I → MarkData := fun p => ((p.1.1.val,p.1.2),p.2)
  have cf : Continuous f :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk continuous_snd
  obtain ⟨u,t,hu⟩ := onto l
  obtain ⟨v,s,hv⟩ := onto r
  refine ⟨(u,v),dir,f '' T,ct.image cf,nt.image _ cf.continuousOn,?_,
    ⟨t,((l,u),t),hu,rfl⟩,⟨s,((r,v),s),hv,rfl⟩⟩
  rintro _ ⟨p,hp',rfl⟩
  exact ⟨m p.1.1.property,hits p hp'⟩

def Tips (γ : Circle → ℂ) (ρ : ℂ → ℝ) (inside : Bool) (u : Circle × Circle) :=
  ∀ δ : ℝ, 0 < δ → ∃ h v, dist (h,v) ((0:ℝ),u) < δ ∧ SweepAt γ ρ inside h v

theorem get_tips (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (inside : Bool) : ∃ u, Tips γ ρ inside u := by
  let e := fun n : ℕ => (1 / ((n:ℝ)+1))/2
  have hp (n : ℕ) : 0 < e n := by unfold e; positivity
  have hh (n : ℕ) : e n ≤ 1/2 :=
    div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
      (by simp)) (by norm_num)
  choose w hw using fun n => signed_sweep c inj cr pos bd miss wrap inside (hp n) (hh n)
  obtain ⟨u,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq (fun n => mem_univ (w n))
  have ed : Tendsto (e ∘ φ) atTop (𝓝 0) := by
    simpa [e,Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)).comp hφ.tendsto_atTop
  refine ⟨u,?_⟩
  intro δ hδ
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (ed.prodMk_nhds lim) δ hδ).exists
  exact ⟨_,_,hn,hw (φ n)⟩

theorem good_data {inside dir : Bool} {p : MarkData} (g : Good γ ρ inside dir p) :
    third (start γ p) (finish γ p) ∈ range γ ∧
     (if inside then 0 < ρ (fourth (start γ p) (finish γ p))
      else ρ (fourth (start γ p) (finish γ p)) < 0) := by
  cases inside
  · exact g.2
  exact ⟨g.2.1,g.2.2.1⟩

end SquarePeg.ArcReturn
