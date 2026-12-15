import SquarePeg.BandChoice
import SquarePeg.BandLift
import SquarePeg.OpenCrossing

/-!
# Moving a strict crossing to a side of the rectangle

The second coordinate is a gap. An open isolator M selects some of
the zeros. The bottom test is strict and all its zeros are selected.
There need be no sign condition at the top, which can have unselected
zeros. A whole strict test on one vertical side lies in the isolator.
-/

namespace SquarePeg.Exchange
open Set
open scoped unitInterval

private theorem rectangle_local : LocallyConnectedSpace (I × I) := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  rintro ⟨x,y⟩ U hU
  obtain ⟨A,ha,B,hb,sub⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨a,b,_,hc,ac⟩ := exists_Icc_mem_subset_of_mem_nhds ha
  obtain ⟨c,d,_,hd,bd⟩ := exists_Icc_mem_subset_of_mem_nhds hb
  exact ⟨Icc a b ×ˢ Icc c d,mem_nhds_prod_iff.mpr ⟨_,hc,_,hd,Subset.rfl⟩,
    isPreconnected_Icc.prod isPreconnected_Icc,(prod_mono ac bd).trans sub⟩

private theorem rectangle_band (f : I × I → ℝ) (hf : Continuous f)
    (hr : ∀ z, f z ∈ Icc (0:ℝ) 1) (hl : f (0,0) = 0) (hh : f (1,0) = 1) :
    ∃ U : Set (I × I), IsPreconnected U ∧ (∃ t, (t,0) ∈ U) ∧
      (∀ z ∈ U, f z ∈ Ioo (0:ℝ) 1) ∧
      ∃ W : I × I → ℝ, Continuous W ∧ W (0,0) ≠ W (1,0) ∧
        (∀ z ∈ U, W z = f z) ∧ ∀ z ∉ U, W z = 0 ∨ W z = 1 := by
  letI := rectangle_local
  let H := fun p : I × (I × I) => (σ p.1 * p.2.1, σ p.1 * p.2.2)
  have hH : Continuous H := by
    have m (g : I × (I × I) → I) (hg : Continuous g) :
        Continuous (fun p : I × (I × I) => σ p.1 * g p) := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp
        (unitInterval.continuous_symm.comp continuous_fst)).mul (continuous_subtype_val.comp hg)
    exact (m _ continuous_snd.fst).prodMk (m _ continuous_snd.snd)
  obtain ⟨x,_,W,hw,eq,out,ne⟩ := band_choice f hf hr _ _ hl hh
    ⟨univ,isCompact_univ,isConnected_univ,mem_univ _,mem_univ _⟩
    (band_lift H hH (0,0) (by simp [H]) (by simp [H]) f hf hr)
  let U := connectedComponentIn {y | 0 < f y ∧ f y < 1} x
  have bin (z) (hz : f z = 0 ∨ f z = 1) : W z = 0 ∨ W z = 1 := by
    by_cases h : z ∈ U
    · rwa [eq z h]
    exact out z h
  have mid : (1/2 : ℝ) ∈ W '' range (fun t : I => (t,(0:I))) := by
    have h := (isPreconnected_range (continuous_id.prodMk
      (continuous_const (y := (0:I))))).intermediate_value
      (mem_range_self (0:I)) (mem_range_self (1:I)) hw.continuousOn
    have k := (isPreconnected_range (continuous_id.prodMk
      (continuous_const (y := (0:I))))).intermediate_value
      (mem_range_self (1:I)) (mem_range_self (0:I)) hw.continuousOn
    rcases bin _ (.inl hl) with a | a <;> rcases bin _ (.inr hh) with b | b
    · exact (ne (a.trans b.symm)).elim
    · exact h (by change (1/2:ℝ) ∈ Icc (W (0,0)) (W (1,0)); rw [a,b]; norm_num)
    · exact k (by change (1/2:ℝ) ∈ Icc (W (1,0)) (W (0,0)); rw [a,b]; norm_num)
    · exact (ne (a.trans b.symm)).elim
  obtain ⟨_,⟨t,rfl⟩,e⟩ := mid
  refine ⟨U,isPreconnected_connectedComponentIn,⟨t,?_⟩,fun _ h =>
    connectedComponentIn_subset {y | 0 < f y ∧ f y < 1} x h,W,hw,ne,eq,out⟩
  by_contra h
  rcases out _ h with a | a <;> linarith

private theorem vertical_band (U : Set (I × I)) (top : ∀ t, (t,1) ∉ U)
    (W : I × I → ℝ) (hw : Continuous W) (ne : W (0,0) ≠ W (1,0))
    (ends : ∀ t : I, t = 0 ∨ t = 1 → (t,0) ∉ U)
    (out : ∀ z ∉ U, W z = 0 ∨ W z = 1) :
    ∃ w : I, (w = 0 ∨ w = 1) ∧ ∃ a b : I, W (w,a) = 1/4 ∧ W (w,b) = 3/4 ∧
      ∀ t ∈ uIcc a b, (w,t) ∈ U := by
  have topEq : W (0,1) = W (1,1) := by
    have f := hw.comp (continuous_id.prodMk (continuous_const (y := (1:I))))
    have bad (a b : I) (ha : W (a,1) = 0) (hb : W (b,1) = 1) : False := by
      obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value
        (mem_univ a) (mem_univ b) f.continuousOn
        (show (1/2:ℝ) ∈ Icc (W (a,1)) (W (b,1)) by rw [ha,hb]; norm_num)
      change W (t,1) = 1/2 at ht
      rcases out _ (top t) with h | h <;> linarith
    rcases out _ (top 0) with a | a <;> rcases out _ (top 1) with b | b
    · exact a.trans b.symm
    · exact (bad _ _ a b).elim
    · exact (bad _ _ b a).elim
    · exact a.trans b.symm
  obtain ⟨w,hw',diff⟩ : ∃ w : I, (w = 0 ∨ w = 1) ∧ W (w,0) ≠ W (w,1) := by
    by_cases h : W (0,0) = W (0,1)
    · exact ⟨1,.inr rfl,fun k => ne (h.trans (topEq.trans k.symm))⟩
    exact ⟨0,.inl rfl,h⟩
  have bin := out _ (ends w hw')
  obtain ⟨c,d,hc,hd⟩ : ∃ c d : I, W (w,c) = 0 ∧ W (w,d) = 1 := by
    rcases bin with a | a <;> rcases out _ (top w) with b | b
    · exact (diff (a.trans b.symm)).elim
    · exact ⟨0,1,a,b⟩
    · exact ⟨1,0,b,a⟩
    · exact (diff (a.trans b.symm)).elim
  obtain ⟨S,hs,im⟩ := open_strip_crossing (f := fun t : I => W (w,t))
    (hw.comp (continuous_const.prodMk continuous_id)) c d hc.le hd.ge
  obtain ⟨a,ha,ea⟩ := (show (1/4:ℝ) ∈ (fun t => W (w,t)) '' S by rw [im]; norm_num)
  obtain ⟨b,hb,eb⟩ := (show (3/4:ℝ) ∈ (fun t => W (w,t)) '' S by rw [im]; norm_num)
  refine ⟨w,hw',a,b,ea,eb,fun t ht => ?_⟩
  have hm : W (w,t) ∈ Ioo (0:ℝ) 1 := im ▸ mem_image_of_mem _
    (hs.isPreconnected.ordConnected.uIcc_subset ha hb ht)
  by_contra h
  rcases out _ h with e | e <;> linarith [hm.1,hm.2]

/-- A selected crossing along the bottom forces a strict crossing in
the same open isolator at a fixed first coordinate. The conclusion
includes the entire interval between the two signs, even if there
is a continuum of zeros on that interval. -/
theorem marked_wall (F : I × I → ℝ) (hf : Continuous F) {M : Set (I × I)}
    (ho : IsOpen M) (avoid : ∀ z ∈ frontier M, F z ≠ 0)
    (top : ∀ t, (t,1) ∉ M) (bottom : ∀ t, F (t,0) = 0 → (t,0) ∈ M)
    (lo : F (0,0) < 0) (hi : 0 < F (1,0)) :
    ∃ w : I, (w = 0 ∨ w = 1) ∧ ∃ a b : I, F (w,a) < 0 ∧ 0 < F (w,b) ∧
      ∀ t ∈ uIcc a b, (w,t) ∈ M := by
  let E := (frontier M ∪ ({z : I × I | z.2 = 0} ∩ Mᶜ)) ∪ {(0,0),(1,0)}
  have hE : IsClosed E := (isClosed_frontier.union
    ((isClosed_eq continuous_snd continuous_const).inter ho.isClosed_compl)).union
    ((finite_singleton _).insert _).isClosed
  have free : ∀ z ∈ E, F z ≠ 0 := by
    rintro z ((h|⟨h,hm⟩)|h)
    · exact avoid _ h
    · obtain ⟨x,y⟩ := z
      change y = 0 at h
      subst y
      exact fun he => hm (bottom x he)
    · rcases h with rfl | h
      · exact lo.ne
      rw [mem_singleton_iff] at h
      rw [h]
      exact hi.ne'
  obtain ⟨z,hz,small⟩ := hE.isCompact.exists_isMinOn
    (show E.Nonempty from ⟨(0,0),.inr (.inl rfl)⟩) hf.abs.continuousOn
  let r := |F z|
  have pos : 0 < r := abs_pos.mpr (free _ hz)
  have den : 0 < 2*r := by linarith
  let v := fun p => (F p + r) / (2*r)
  let f := fun p => max 0 (min 1 (v p))
  have cf : Continuous f :=
    continuous_const.max (continuous_const.min ((hf.add continuous_const).div_const _))
  have bound (p) : f p ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have left : f (0,0) = 0 := by
    have h : r ≤ |F (0,0)| := small (show ((0:I),(0:I)) ∈ E from .inr (.inl rfl))
    rw [abs_of_neg lo] at h
    exact max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (by linarith) den.le))
  have right : f (1,0) = 1 := by
    have h : r ≤ |F (1,0)| := small (show ((1:I),(0:I)) ∈ E from .inr (.inr rfl))
    rw [abs_of_pos hi] at h
    have hv : 1 ≤ v (1,0) := (le_div_iff₀ den).mpr (by linarith)
    unfold f
    rw [min_eq_left hv,max_eq_right zero_le_one]
  obtain ⟨U,con,⟨t,ht⟩,band,W,cw,ne,eq,out⟩ := rectangle_band f cf bound left right
  have val (p) (hp : p ∈ U) : F p + r = W p * (2*r) := by
    obtain ⟨h,k⟩ := band p hp
    change 0 < max 0 (min 1 (v p)) at h
    have he : f p = min 1 (v p) := max_eq_right ((lt_max_iff.mp h).resolve_left
      (lt_irrefl _)).le
    rw [he] at k
    rw [eq _ hp,he,min_eq_right ((min_lt_iff.mp k).resolve_left (lt_irrefl _)).le]
    exact (div_eq_iff den.ne').mp rfl
  have outside (p) (hp : p ∈ U) : p ∉ E := by
    intro he
    have h : r ≤ |F p| := small he
    have b := band _ hp
    rw [← eq p hp] at b
    have h₁ := mul_pos b.1 den
    have h₂ := mul_lt_mul_of_pos_right b.2 den
    exact not_lt.mpr h (abs_lt.mpr ⟨by linarith [val _ hp],by linarith [val _ hp]⟩)
  have inside : U ⊆ M := by
    apply IsPreconnected.subset_left_of_subset_union ho isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ hm hc => hc (subset_closure hm)) _ _ con
    · intro p hp
      by_cases h : p ∈ closure M
      · left
        by_contra hn
        exact outside p hp (.inl (.inl ⟨h,fun q => hn (interior_subset q)⟩))
      exact .inr h
    · exact ⟨(t,0),ht,by
        by_contra h
        exact outside _ ht (.inl (.inr ⟨rfl,h⟩))⟩
  obtain ⟨w,hw,a,b,ha,hb,sub⟩ := vertical_band U (fun s h => top s (inside h))
    W cw ne (by
      rintro s (rfl | rfl) h
      · exact outside _ h (.inr (.inl rfl))
      · exact outside _ h (.inr (.inr rfl))) out
  have va := val _ (sub a left_mem_uIcc)
  have vb := val _ (sub b right_mem_uIcc)
  rw [ha] at va
  rw [hb] at vb
  exact ⟨w,hw,a,b,by linarith,by linarith,fun s h => inside (sub s h)⟩

end SquarePeg.Exchange
