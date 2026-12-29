import SquarePeg.PrescribedTransfers

/-! A jump of the localized test gives opposite genuine contacts on the same
one-mark motion. The open interval between them belongs to the chosen component. -/
noncomputable section
namespace SquarePeg.Quadrant
open Set Real Support RelativePhase Exchange Slanted
open scoped unitInterval

private theorem isolate {u v : I} {L : I → ℝ} (uv : u ≤ v)
    (cl : ContinuousOn L (Icc u v)) (diff : L u ≠ L v)
    (eq : Circle.exp (L v) = Circle.exp (L u)) :
    ∃ a b : I, u ≤ a ∧ a < b ∧ b ≤ v ∧ L a ≠ L b ∧
      Circle.exp (L a) = Circle.exp (L u) ∧ Circle.exp (L b) = Circle.exp (L u) ∧
      ∀ t ∈ Ioo a b, Circle.exp (L t) ≠ Circle.exp (L u) := by
  let T := Icc u v ∩ L ⁻¹' {L u}
  have ct : IsClosed T := cl.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨a,⟨ha,ea⟩,last⟩ := ct.isCompact.exists_isGreatest
    ⟨u,left_mem_Icc.mpr uv,rfl⟩
  change L a = L u at ea
  let S := Icc a v ∩ (fun t => |L t - L u|) ⁻¹' Ici (2*π)
  have cl' := cl.mono (Icc_subset_Icc_left ha.1)
  have cs : IsClosed S := (cl'.sub continuousOn_const).abs.preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Ici
  have far (t) (h : L t ≠ L u) (e : Circle.exp (L t) = Circle.exp (L u)) :
      2*π ≤ |L t - L u| := by
    by_contra! bad
    obtain ⟨l,r⟩ := abs_lt.mp bad
    rcases lt_or_gt_of_ne h with g|g
    · exact ChordAngle.apart g (by linarith) e.symm
    · exact ChordAngle.apart g (by linarith) e
  obtain ⟨b,⟨⟨ab,bv⟩,eb⟩,first⟩ := cs.isCompact.exists_isLeast
    ⟨v,right_mem_Icc.mpr ha.2,far v diff.symm eq⟩
  change 2*π ≤ |L b - L u| at eb
  have ne : L a ≠ L b := by
    intro h; rw [← h,ea,sub_self,abs_zero] at eb; exact not_le.mpr two_pi_pos eb
  have e : |L b - L u| = 2*π := by
    obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ab
      ((cl'.sub (continuousOn_const (c := L u))).abs.mono (Icc_subset_Icc_right bv))
      (show 2*π ∈ Icc |L a - L u| |L b - L u| from
        ⟨by rw [ea,sub_self,abs_zero]; exact two_pi_pos.le,eb⟩)
    have wb := first (show w ∈ S from ⟨⟨hw.1,hw.2.trans bv⟩,le_of_eq ew.symm⟩)
    rwa [le_antisymm wb hw.2]
  have en : Circle.exp (L b) = Circle.exp (L u) := by
    rw [← div_eq_one,← Circle.exp_sub]
    rcases (abs_eq two_pi_pos.le).mp e with e|e
    · rw [e,Circle.exp_two_pi]
    · rw [e,Circle.exp_neg,Circle.exp_two_pi,inv_one]
  refine ⟨a,b,ha.1,ab.lt_of_ne (fun h => ne (congrArg L h)),bv,ne,
    congrArg _ ea,en,?_⟩
  intro t ht h
  have m : t ∈ Icc a v := ⟨ht.1.le,ht.2.le.trans bv⟩
  have neq : L t ≠ L u := fun eu =>
    not_le.mpr ht.1 (last ⟨⟨ha.1.trans m.1,m.2⟩,eu⟩)
  exact not_le.mpr ht.2 (first ⟨m,far t neq h⟩)

private theorem axis {z : Circle} (re : 0 ≤ (z:ℂ).re) (im : 0 ≤ (z:ℂ).im)
    (e : z^4 = 1) : z = Circle.exp 0 ∨ z = Circle.exp (π/2) := by
  have l := Complex.arg_nonneg_iff.mpr im
  have r := Complex.arg_le_pi_div_two_iff.mpr (Or.inl re)
  rcases l.eq_or_lt with a|a
  · exact .inl ((Circle.exp_arg z).symm.trans (congrArg _ a.symm))
  rcases r.eq_or_lt with b|b
  · exact .inr ((Circle.exp_arg z).symm.trans (congrArg _ b))
  rw [pow4] at e
  exact False.elim (ChordAngle.apart (s := 0) (t := 4*(z:ℂ).arg)
    (by linarith) (by linarith) (e.trans Circle.exp_zero.symm))

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {x : Pair}

theorem localized_passage {f : I → Pair} (cf : Continuous f) (fd : ∀ t, f t ∈ distinct)
    (d : Defining γ ρ) (cg : Continuous γ) (inj : Function.Injective γ)
    (miss : ¬ HasCenteredSquare (range γ))
    {u v : I} (uv : u ≤ v) (left : direction γ ρ (f u) ∉ closure sector)
    (right : direction γ ρ (f v) ∉ closure sector)
    (jump : Changes (fun t => marked γ ρ x (f t).1 (f t).2) u v) :
    ∃ a b t : I, u < a ∧ a < t ∧ t < b ∧ b < v ∧
      ((direction γ ρ (f a) = Circle.exp 0 ∧ direction γ ρ (f b) = Circle.exp (π/2)) ∨
       (direction γ ρ (f a) = Circle.exp (π/2) ∧ direction γ ρ (f b) = Circle.exp 0)) ∧
      (∀ w ∈ Ioo a b, f w ∈ pathComponentIn x (inside γ ρ)) ∧
      marked γ ρ x (f t).1 (f t).2 = 1 := by
  let z := direction γ ρ ∘ f
  let M := fun t => marked γ ρ x (f t).1 (f t).2
  have cz : Continuous z := (d.phase_cont cg inj miss).comp_continuous cf fd
  have cm : Continuous M := (mark_cont d cg inj miss x).comp_continuous cf fd
  have out (t) (ht : z t ∉ closure sector) : M t = Circle.exp π := by
    have no : f t ∉ pathComponentIn x (inside γ ρ) :=
      fun h => ht (subset_closure (pathComponentIn_subset h).2)
    change Circle.exp π * mask _ _ (f t) = _
    rw [mask_off no,mul_one]
  obtain ⟨L,cl,el,change⟩ := jump
  change L u - cut 0 (M u) ≠ L v - cut 0 (M v) at change
  rw [out u left,out v right] at change
  have e (t) (h : t ∈ Icc u v) : Circle.exp (L t) = M t := el t h
  have eu := (e u (left_mem_Icc.mpr uv)).trans (out u left)
  have ev := (e v (right_mem_Icc.mpr uv)).trans (out v right)
  obtain ⟨a,b,ua,ab,bv,ne,ea,eb,mid⟩ := isolate uv cl
    (fun h => change (by rw [h])) (ev.trans eu.symm)
  have sub : Icc a b ⊆ Icc u v := Icc_subset_Icc ua bv
  have int (s) (hs : s ∈ Ioo a b) : f s ∈ pathComponentIn x (inside γ ρ) := by
    by_contra bad
    apply mid s hs
    rw [e s (sub (Ioo_subset_Icc_self hs)),eu]
    change Circle.exp π * mask _ _ (f s) = _
    rw [mask_off bad,mul_one]
  have inC (s) (hs : s ∈ Icc a b) : z s ∈ closure sector :=
    MapsTo.closure (f := z) (s := Ioo a b) (t := sector)
      (fun w hw => (pathComponentIn_subset (int w hw)).2) cz
      (by rwa [closure_Ioo ab.ne])
  have meq : EqOn M (fun s => Circle.exp π * z s ^ 4) (Icc a b) := by
    rw [← closure_Ioo ab.ne]
    apply EqOn.closure _ cm (continuous_const.mul (cz.pow 4))
    exact fun s hs => congrArg (Circle.exp π * ·) (mask_on (int s hs))
  have co : Continuous (fun w : Circle => (w : ℂ)) := continuous_subtype_val
  have nn (s) (hs : s ∈ Icc a b) : 0 ≤ (z s:ℂ).re ∧ 0 ≤ (z s:ℂ).im :=
    closure_minimal (s := sector)
      (t := {w : Circle | 0 ≤ (w:ℂ).re} ∩ {w : Circle | 0 ≤ (w:ℂ).im})
      (fun _ h => ⟨h.1.le,h.2.le⟩)
      ((isClosed_le continuous_const (Complex.continuous_re.comp co)).inter
       (isClosed_le continuous_const (Complex.continuous_im.comp co))) (inC s hs)
  have ca : ContinuousOn (fun s => (z s : ℂ).arg) (Icc a b) := by
    intro s hs
    refine (Complex.continuousAt_arg ?_).comp_continuousWithinAt
      (f := fun u => (z u : ℂ)) ((co.comp cz).continuousWithinAt)
    apply Complex.mem_slitPlane_iff.mpr
    exact or_iff_not_imp_right.mpr fun h => (nn s hs).1.lt_of_ne fun r =>
      (z s).coe_ne_zero (Complex.ext r.symm (not_not.mp h))
  have eq (s) (hs : s ∈ Icc a b) :
      Circle.exp (L s - 4*(z s:ℂ).arg) = Circle.exp π := by
    rw [Circle.exp_sub,e _ (sub hs),meq hs,← pow4,mul_div_cancel_right]
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have zz : z a ≠ z b := by
    intro same
    have j := constant_exp isPreconnected_Icc ((cl.mono sub).sub (continuousOn_const.mul ca))
      eq ha hb
    rw [same] at j
    exact ne (by linarith)
  have endp (s) (hs : s ∈ Icc a b) (es : Circle.exp (L s) = Circle.exp (L u)) :
      z s = Circle.exp 0 ∨ z s = Circle.exp (π/2) := by
    apply axis (nn s hs).1 (nn s hs).2
    apply mul_left_cancel (a := Circle.exp π)
    rw [← (show M s = Circle.exp π * z s ^ 4 from meq hs),← e _ (sub hs),es,eu,mul_one]
  have roles : (z a = Circle.exp 0 ∧ z b = Circle.exp (π/2)) ∨
      (z a = Circle.exp (π/2) ∧ z b = Circle.exp 0) := by
    rcases endp a ha ea with l|l <;> rcases endp b hb eb with r|r
    · exact (zz (l.trans r.symm)).elim
    · exact .inl ⟨l,r⟩
    · exact .inr ⟨l,r⟩
    · exact (zz (l.trans r.symm)).elim
  have center : ∃ t ∈ Ioo a b, M t = 1 := by
    refine Classical.byContradiction ?_
    intro no
    have avoid (s) (hs : s ∈ Icc a b) : M s ≠ Circle.exp 0 := by
      rw [Circle.exp_zero]
      rcases hs.1.eq_or_lt with h|h
      · subst s; rw [← e _ (sub ha),ea,eu]; exact Circle.exp_pi_ne_one
      rcases hs.2.eq_or_lt with j|j
      · subst s; rw [← e _ (sub hb),eb,eu]; exact Circle.exp_pi_ne_one
      exact fun w => no ⟨s,⟨h,j⟩,w⟩
    have v' := constant_exp (v := 1) isPreconnected_Icc
      ((cl.mono sub).sub (cut_cont continuousOn_const cm.continuousOn avoid))
      (fun s hs => by rw [Circle.exp_sub,e _ (sub hs),exp_cut,div_self']) ha hb
    rw [← e _ (sub ha),← e _ (sub hb),ea,eb] at v'
    exact ne (by linarith)
  obtain ⟨t,ht,h⟩ := center
  exact ⟨a,b,t,ua.lt_of_ne (fun e => left (e.symm ▸ inC a ha)),ht.1,ht.2,
    bv.lt_of_ne (fun e => right (e ▸ inC b hb)),roles,int,h⟩

end SquarePeg.Quadrant
