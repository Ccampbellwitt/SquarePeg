import SquarePeg.GapContinuation
import SquarePeg.TurnFilter

/-!
# Continuing on the zero set of an alternating integer

On discarded components use a perpendicular test and contract
the direction field to its value at the origin. No discarded point
can solve the new equation. The direction can depend on the tuple.
-/

noncomputable section
namespace SquarePeg.BandLocalization
open Set Real ChartBundle InvariantFour BalancedContinuum GapSlice
  GapContinuation CrossingMask
open scoped unitInterval

variable {γ : ℝ → ℂ} {b : I → ℝ} {g : Four → ℂ} {w : I × Four → ℂ}
  {l : ℝ} {h : Four → ℝ} {q : Four}

private theorem cutoff {S : Set Four} (cs : IsCompact S) (ch : ContinuousOn h S)
    (gap : ∀ q ∈ S, h q ≠ 0 → 1 ≤ |h q|) :
    ∃ e : Four → I, Continuous e ∧ (∀ q ∈ S, h q = 0 → e q = 1) ∧
      ∀ q ∈ S, h q ≠ 0 → e q = 0 := by
  let L := {q ∈ S | 1 ≤ |h q|}
  let R := {q ∈ S | h q = 0}
  have hl : IsClosed L := cs.isClosed.isClosed_le continuousOn_const ch.abs
  have hr : IsClosed R := cs.isClosed.isClosed_eq ch continuousOn_const
  have hd : Disjoint L R := by
    refine disjoint_left.mpr (fun q he hz => ?_)
    have h₁ := he.2
    rw [hz.2,abs_zero] at h₁
    exact (not_le.mpr one_pos) h₁
  obtain ⟨u,h₀,h₁,hu⟩ := exists_continuous_zero_one_of_isClosed hl hr hd
  exact ⟨fun q => ⟨u q,hu q⟩,u.continuous.subtype_mk _,
    fun q hq e => Subtype.ext (h₁ ⟨hq,e⟩),
    fun q hq ne => Subtype.ext (h₀ ⟨hq,gap q hq ne⟩)⟩

/-- No flip condition on g is needed off the selected components. -/
theorem select (D : ChartData γ) (cb : Continuous b) (hl : 0 < l)
    (hb : ∀ t, b t ∈ Icc l (1-l))
    (ch : ContinuousOn h (band γ l))
    (anti : ∀ q ∈ band γ l, h (rot q) = -h q)
    (gap : ∀ q ∈ band γ l, h q ≠ 0 → 1 ≤ |h q|)
    (cg : ContinuousOn g (band γ l))
    (flip : ∀ q ∈ band γ l, h q = 0 → g (rot q) = -g q)
    (ng : ∀ q ∈ band γ l, h q = 0 → g q ≠ 0)
    (cw : Continuous w) (uw : ∀ p, ‖w p‖ = 1) :
    Crosses {p ∈ fieldRoots γ b g w | h p.2 = 0} := by
  obtain ⟨e,ce,good,bad⟩ := cutoff (compact_band D l) ch gap
  let z := w (0,0)
  have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from uw _]; norm_num)
  let a := fun q => ((e q : ℝ):ℂ)*g q + (h q:ℂ)*Complex.I*z
  let v := fun p : I × Four => w (e p.2 * p.1, (e p.2 : ℝ) • p.2)
  have ce' : Continuous (fun p : I × Four => (e p.2 : ℝ)) :=
    continuous_subtype_val.comp (ce.comp continuous_snd)
  have cp : Continuous (fun p : I × Four => e p.2 * p.1) :=
    (ce'.mul (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  have cv : Continuous v := cw.comp (cp.prodMk (ce'.smul continuous_snd))
  have uv (p) : ‖v p‖ = 1 := uw _
  have ca : ContinuousOn a (band γ l) :=
    ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp ce)).continuousOn.mul cg).add
      (((Complex.continuous_ofReal.comp_continuousOn ch).mul continuousOn_const).mul
        continuousOn_const)
  have ha (q) (hq : q ∈ band γ l) (eq : h q = 0) : a q = g q := by
    simp [a,good q hq eq,eq]
  have da (q) (hq : q ∈ band γ l) (ne : h q ≠ 0) : a q = (h q:ℂ)*Complex.I*z := by
    simp [a,bad q hq ne]
  have fa (q) (hq : q ∈ band γ l) : a (rot q) = -a q := by
    have hr := band_rot D hq
    by_cases eq : h q = 0
    · rw [ha q hq eq,ha _ hr (by rw [anti q hq,eq,neg_zero]),flip q hq eq]
    rw [da q hq eq,da _ hr (by rw [anti q hq]; exact neg_ne_zero.mpr eq),
      anti q hq,Complex.ofReal_neg,neg_mul,neg_mul]
  have na (q) (hq : q ∈ band γ l) : a q ≠ 0 := by
    by_cases eq : h q = 0
    · rw [ha q hq eq]
      exact ng _ hq eq
    rw [da q hq eq]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr eq) Complex.I_ne_zero) nz
  obtain ⟨S,hs,cs,ks,cover⟩ := continue_on_band D cb hl hb ca fa na cv uv
  refine ⟨S,?_,cs,ks,cover⟩
  rintro ⟨t,q⟩ hp
  obtain ⟨hq,eq⟩ := hs hp
  have mem : q ∈ band γ l := ⟨b t,hb t,hq⟩
  change a q = (‖a q‖ : ℂ) * v (t,q) at eq
  have hh : h q = 0 := by
    by_cases hx : h q = 0
    · exact hx
    have dv : v (t,q) = z := by simp [v,bad q mem hx,z]
    rw [dv, da _ mem hx] at eq
    have eq' := mul_right_cancel₀ nz eq
    exact (hx (by simpa using congrArg Complex.im eq')).elim
  have vg : v (t,q) = w (t,q) := by simp [v,good q mem hh]
  rw [ha _ mem hh, vg] at eq
  exact ⟨⟨hq,eq⟩,hh⟩

open TurnLabels TurnFilter

/-- On every compact spacing path one can continue the test
with both opposite-side offsets identically zero. -/
theorem zero_pair (D : ChartData γ) (cb : Continuous b)
    (hb : ∀ t, b t ∈ Ioo (0:ℝ) 1)
    (cg : ContinuousOn g {q | Ordered γ q})
    (flip : ∀ q, Ordered γ q → Midpoint q → labels D q = (0,0) → g (rot q) = -g q)
    (ng : ∀ q, Ordered γ q → Midpoint q → labels D q = (0,0) → g q ≠ 0)
    (cw : Continuous w) (uw : ∀ p, ‖w p‖ = 1) :
    Crosses {p ∈ fieldRoots γ b g w | labels D p.2 = (0,0)} := by
  obtain ⟨l,hl,h⟩ := compact_spacing cb hb
  have ho : band γ l ⊆ {q | Ordered γ q} := by
    rintro p ⟨β,hβ,hp⟩
    exact ordered_root D (interior_of_band hl hβ) hp
  have hm (q) (hq : q ∈ band γ l) : Midpoint q := by
    obtain ⟨_,_,hr⟩ := hq
    exact hr.1
  have hz (q) (hq : q ∈ band γ l) : index D q = 0 → labels D q = (0,0) :=
    (index_zero D (ho hq) (hm q hq)).mp
  obtain ⟨S,hs,cs,ks,cover⟩ := select D cb hl h ((continuous_index D).mono ho)
    (fun _ hq => index_rot D (ho hq)) (fun q hq => index_gap D (ho hq) (hm q hq))
    (cg.mono ho) (fun q hq eq => flip q (ho hq) (hm q hq) (hz q hq eq))
    (fun q hq eq => ng q (ho hq) (hm q hq) (hz q hq eq)) cw uw
  refine ⟨S,?_,cs,ks,cover⟩
  intro p hp
  obtain ⟨hr,e⟩ := hs hp
  exact ⟨hr,hz p.2 ⟨_,h p.1,hr.1⟩ e⟩

end SquarePeg.BandLocalization
end
