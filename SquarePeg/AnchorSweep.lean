import SquarePeg.ExteriorBarrier
import SquarePeg.AnchorArc
import SquarePeg.BarrierSpokes

/-!
# A full subarc of genuine fourth marks on the same family

At a positive-scale exterior barrier, replace the missing corner
P by Y in the open segment from P to r C + (1−r) B. For every
closed range of weights 0 < ε ≤ r ≤ 1 one connected subset of
the marked incidence realizes all weights and a whole arc about Q.
-/

noncomputable section
namespace SquarePeg.Support
open Set Spokes
open scoped unitInterval

abbrev Window (ε : ℝ) := I × ↥(Icc ε 1)

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {rev : Bool}
  {n : Circle} {Q : ℂ} {C : I → ℂ} {W : ℝ} {K : Set Mark}

private theorem undo {P Y A B : ℂ} {r s : ℝ}
    (e : outward n Q Y = outward n Q P +
      s • (target (outward n Q A) (outward n Q B) r - outward n Q P)) :
    Y = P + s • (target A B r - P) := by
  suffices e : Y - Q = P + s • (target A B r - P) - Q from sub_left_inj.mp e
  apply (div_left_inj' n.coe_ne_zero).mp
  unfold outward target at e
  unfold target
  simp only [Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at e ⊢
  rw [e]
  ring

theorem cornerB_cont (rev : Bool) : Continuous (fun p : ℂ × ℂ => cornerB rev p.1 p.2) := by
  cases rev <;> simp only [cornerB,Bool.false_eq_true,↓reduceIte,first,second] <;> fun_prop

/-- Both parameters occur jointly, with the parameter of C retained. -/
theorem Barrier.anchor_sweep (h : Barrier γ ρ rev n Q C W K) (d : Defining γ ρ)
    (hγ : Continuous γ) (inj : Function.Injective γ)
    {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    ∃ Y : I → ℂ, Continuous Y ∧ Function.Injective Y ∧
      (∀ s, Y s ∈ range γ) ∧ (∃ t ∈ Ioo (0:I) 1, Y t = Q) ∧
      ∃ S : Set (Window ε × K), IsCompact S ∧ IsConnected S ∧
        (∀ z ∈ S, ∃ s ∈ Ioo (0:ℝ) 1,
          Y z.1.1 = z.2.val.1 + s • (target (C z.2.val.2)
            (cornerB rev z.2.val.1 (C z.2.val.2)) z.1.2.val - z.2.val.1)) ∧
        ∀ w : Window ε, ∃ p : K, (w,p) ∈ S := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp h.conn
  letI : ConnectedSpace (Icc ε 1) := isConnected_iff_connectedSpace.mp (isConnected_Icc he.2)
  let P := fun p : K => outward n Q p.val.1
  let A := fun p : K => outward n Q (C p.val.2)
  let B := fun p : K => outward n Q (cornerB rev p.val.1 (C p.val.2))
  have cp : Continuous P := (outward_cont n Q).comp continuous_subtype_val.fst
  have ca : Continuous A := (outward_cont n Q).comp (h.cont.comp continuous_subtype_val.snd)
  have cb : Continuous B := (outward_cont n Q).comp ((cornerB_cont rev).comp
    (continuous_subtype_val.fst.prodMk (h.cont.comp continuous_subtype_val.snd)))
  have pn (x : K) : P x ≠ 0 := by
    obtain ⟨δ,hδ,bound⟩ := h.bounds
    have e : x.val.1 ≠ Q := by
      intro eq
      have t := (bound _ x.property).2.1
      rw [eq,(d.zero _).mpr h.anchor] at t
      linarith
    exact div_ne_zero (sub_ne_zero.mpr e) n.coe_ne_zero
  have br (x : K) : (B x).re ≤ 0 :=
    (h.strip _ ((d.zero _).mpr (h.corners _ x.property).1).ge).2
  obtain ⟨a,ha,ar,ai⟩ := h.low
  obtain ⟨b,hb,br',bi⟩ := h.high
  obtain ⟨U,op,mem,sw⟩ := near_support (Window ε) cp ca cb
    (fun p => h.out _ p.property) pn (fun p => h.width _) br
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) ar ai br' bi he
  obtain ⟨Y,cy,iy,y,start⟩ := anchor_arc hγ inj h.anchor
    (op.preimage (outward_cont n Q)) (by simpa [outward] using mem)
  let R := fun z : Window ε × K => outward n Q (Y z.1.1)
  have cR : Continuous R := (outward_cont n Q).comp (cy.comp continuous_fst.fst)
  obtain ⟨S,ks,cs,eq,full⟩ := sw R (fun z => z.1.2.val) cR (by fun_prop)
    (fun z => (y z.1.1).2) (fun z => (h.strip _ ((d.zero _).mpr (y z.1.1).1).ge).2)
    (fun z => z.1.2.property)
  refine ⟨Y,cy,iy,fun t => (y t).1,start,S,ks,cs,fun z hz => ?_,full⟩
  obtain ⟨s,hs,e⟩ := eq z hz
  exact ⟨s,hs,undo e⟩

end SquarePeg.Support
