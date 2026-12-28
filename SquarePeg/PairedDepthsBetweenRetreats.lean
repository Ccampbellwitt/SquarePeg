import SquarePeg.PairedDepthsSheetSplit

/-! # A third inner root and both gap signs between equal-action retreats -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {s t h H L : ℝ}

def retreatGap (f g : ℝ → ℝ) (s t z : ℝ) := z - f (s-z) - g (t-z)

theorem action_retreat_deriv (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z) (s t z : ℝ) :
    HasDerivAt (fun u => depthAction F G (s,t,u)) (-retreatGap f g s t z) z := by
  convert (joint_derivative e j s t z).add
    ((((hasDerivAt_id' z).pow 2).const_sub ((t-s)^2)).div_const 2) using 1
  unfold retreatGap
  ring

theorem inner_between_actions (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z) (lt : h < H)
    (same : depthAction F G (s,t,h) = depthAction F G (s,t,H)) :
    ∃ y ∈ Ioo h H, retreatGap f g s t y = 0 := by
  let W := fun u => depthAction F G (s,t,u)
  have c : Continuous W := continuous_iff_continuousAt.mpr fun z =>
    (action_retreat_deriv e j s t z).continuousAt
  obtain ⟨y,hy,d⟩ := exists_hasDerivAt_eq_slope W (fun z => -retreatGap f g s t z)
    lt c.continuousOn (fun z _ => action_retreat_deriv e j s t z)
  change W h = W H at same
  exact ⟨y,hy,by simpa [same] using d⟩

private theorem two_slopes {W Q : ℝ → ℝ} (d : ∀ z, HasDerivAt W (Q z) z)
    (same : W h = W H) (nz : ∃ z ∈ Ioo h H, Q z ≠ 0) :
    (∃ u ∈ Ioo h H, Q u < 0) ∧ ∃ v ∈ Ioo h H, 0 < Q v := by
  have c : Continuous W := continuous_iff_continuousAt.mpr fun z => (d z).continuousAt
  have ne : ∃ z ∈ Ioo h H, W z ≠ W h := by
    by_contra! all
    obtain ⟨z,hz,k⟩ := nz
    have eq : W =ᶠ[nhds z] (fun _ => W h) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) (fun x hx => all x hx)
    exact k ((d z).unique ((hasDerivAt_const z (W h)).congr_of_eventuallyEq eq))
  obtain ⟨z,hz,k⟩ := ne
  obtain ⟨u,hu,eu⟩ := exists_hasDerivAt_eq_slope W Q hz.1 c.continuousOn (fun z _ => d z)
  obtain ⟨v,hv,ev⟩ := exists_hasDerivAt_eq_slope W Q hz.2 c.continuousOn (fun z _ => d z)
  have uh : u ∈ Ioo h H := ⟨hu.1,hu.2.trans hz.2⟩
  have vh : v ∈ Ioo h H := ⟨hz.1.trans hv.1,hv.2⟩
  rw [← same] at ev
  rcases lt_or_gt_of_ne k with a|a
  · exact ⟨⟨u,uh,eu.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr a) (sub_pos.mpr hz.1))⟩,
      v,vh,by rw [ev]; exact div_pos (sub_pos.mpr a) (sub_pos.mpr hz.2)⟩
  exact ⟨⟨v,vh,ev.trans_lt (div_neg_of_neg_of_pos (sub_neg.mpr a) (sub_pos.mpr hz.2))⟩,
    u,uh,by rw [eu]; exact div_pos (sub_pos.mpr a) (sub_pos.mpr hz.1)⟩

/-- A stationary placement between the inner marks must differ from
the common outer pair. In particular the original inner gap cannot
vanish everywhere between the two retreats. -/
theorem gap_oscillation (e : ∀ z, HasDerivAt F (f z) z)
    (j : ∀ z, HasDerivAt G (g z) z)
    (same : depthAction F G (s,t,h) = depthAction F G (s,t,H))
    (gap : H < f s + g t) {S T k : ℝ} (p : FixedShiftStationary f g (t-s) S T k)
    (inside : S-k ∈ Ioo (s-H) (s-h)) :
    (∃ u ∈ Ioo h H, retreatGap f g s t u < 0) ∧
      ∃ v ∈ Ioo h H, 0 < retreatGap f g s t v := by
  let z := s-(S-k)
  have hz : z ∈ Ioo h H := ⟨by unfold z; linarith [inside.2],
    by unfold z; linarith [inside.1]⟩
  have nz : -retreatGap f g s t z ≠ 0 := by
    intro zero
    unfold retreatGap at zero
    rw [show s-z = S-k by unfold z; ring,show t-z = T-k by unfold z; linarith [p.shift]] at zero
    have eq : z = k := by linarith only [zero,p.inner]
    have a : S = s := by unfold z at eq; linarith
    have b : T = t := by linarith [p.shift]
    have o := p.outer
    rw [a,b] at o
    linarith only [o,eq,hz.2,gap]
  obtain ⟨⟨u,hu,up⟩,v,hv,vp⟩ :=
    two_slopes (action_retreat_deriv e j s t) same ⟨z,hz,nz⟩
  exact ⟨⟨v,hv,neg_pos.mp vp⟩,u,hu,neg_neg_iff_pos.mp up⟩

end SquarePeg.ArcReturn.PairedDepths
end
