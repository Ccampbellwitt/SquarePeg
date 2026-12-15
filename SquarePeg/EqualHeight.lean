import SquarePeg.ContactPasting

/-! Matching two continuous scales on compact connected families. -/

namespace SquarePeg.Exchange
open Set RelativePhase
open scoped Real unitInterval

private theorem full_turn {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {v : Y → ℝ} (hv : Continuous v) (c d : Y) (hc : v c = 0) (hd : v d = 2 * π) :
    Essential {c,d} (fun y => Circle.exp (-v y)) := by
  rintro ⟨l,hl,he,hz⟩
  have h0 : v c + l c = 0 := by simp [hc,hz c (by simp)]
  have h1 : v d + l d = 2 * π := by simp [hd,hz d (by simp)]
  obtain ⟨y,_,hy⟩ := isPreconnected_univ.intermediate_value (mem_univ c) (mem_univ d)
    (hv.add hl).continuousOn (show π ∈ Icc (v c + l c) (v d + l d) by
      rw [h0,h1]; constructor <;> linarith [Real.pi_pos])
  apply Circle.exp_pi_ne_one
  rw [← hy,Circle.exp_add,he,← Circle.exp_add,add_neg_cancel,Circle.exp_zero]

private theorem match_first {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (f : X → ℝ) (g : Y → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : X) (c d : Y) (h0 : f a = g c) (h1 : f b = g d)
    (hF : ∀ x, f x ∈ Icc (f a) (f b)) (hG : ∀ y, g y ∈ Icc (g c) (g d)) :
    ∃ S : Set (X × Y), IsCompact S ∧ IsConnected S ∧ (a,c) ∈ S ∧ (b,d) ∈ S ∧
      (∀ p ∈ S, f p.1 = g p.2) ∧ ∀ x, ∃ y, (x,y) ∈ S := by
  classical
  rcases (hG d).1.eq_or_lt with he | hlt
  · refine ⟨univ,isCompact_univ,isConnected_univ,mem_univ _,mem_univ _,?_,fun _ => ⟨c,mem_univ _⟩⟩
    intro p _
    have hx := hF p.1
    have hy := hG p.2
    rcases hx with ⟨_,_⟩
    rcases hy with ⟨_,_⟩
    linarith
  let Z := {p : X × Y | f p.1 = g p.2}
  have hz : IsClosed Z := isClosed_eq (hf.comp continuous_fst) (hg.comp continuous_snd)
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp hz.isCompact
  let A : Z := ⟨(a,c),h0⟩
  let B : Z := ⟨(b,d),h1⟩
  suffices hits : ∀ (x : X) (R : Set Z), IsClosed R →
      ((x = b ∧ B ∈ R) ∨ ∀ p : Z, p.val.1 = x → p ∈ R) →
      ∃ z ∈ connectedComponent A, z ∈ R by
    obtain ⟨z,hz',e⟩ := hits b {B} isClosed_singleton (.inl ⟨rfl,rfl⟩)
    have hb : B ∈ connectedComponent A := (show z = B from e) ▸ hz'
    refine ⟨Subtype.val '' connectedComponent A,
      isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
      ⟨A,mem_connectedComponent,rfl⟩, ⟨B,hb,rfl⟩, ?_, ?_⟩
    · rintro _ ⟨p,_,rfl⟩
      exact p.property
    · intro x
      obtain ⟨p,hp,e'⟩ := hits x {p | p.val.1 = x}
        (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const)
        (.inr (fun _ h => h))
      exact ⟨p.val.2,p,hp,Prod.ext e' rfl⟩
  intro x R hr hx
  apply Classical.byContradiction
  intro hn
  obtain ⟨V,hV,ha,hsub⟩ := clopen_neighborhood (x := A)
    hr.isOpen_compl (fun p hp h => hn ⟨p,hp,h⟩)
  have out (z : Z) (hz' : z ∈ R) : z ∈ Vᶜ := fun h => hsub h hz'
  obtain ⟨u,hu,hv,_⟩ := exists_continuous_zero_one_of_isClosed
    (hV.isClosed.isCompact.image continuous_subtype_val).isClosed
    (hV.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed (by
      apply disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact hy ((Subtype.ext he : y = x).symm ▸ hx))
  let w := fun p => 2 * π * u p
  have hw : Continuous w := continuous_const.mul u.continuous
  have w0 : w (a,c) = 0 := by
    have h : u (a,c) = 0 := hu ⟨A,ha,rfl⟩
    simp [w,h]
  have w1 (z : Z) (hz' : z ∈ R) : w z.val = 2 * π := by
    have h : u z.val = 1 := hv ⟨z,out z hz',rfl⟩
    simp [w,h]
  have agree (p : X × Y) (hp : f p.1 = g p.2) : Circle.exp (w p) = 1 := by
    by_cases hx : (⟨p,hp⟩ : Z) ∈ V
    · have hh : u p = 0 := hu ⟨⟨p,hp⟩,hx,rfl⟩
      simp [w,hh]
    · have hh : u p = 1 := hv ⟨⟨p,hp⟩,hx,rfl⟩
      simpa only [w,hh,mul_one] using Circle.exp_two_pi
  let F := fun p : X × Y => if f p.1 ≤ g p.2 then Circle.exp (w p) else 1
  have hc : Continuous F := continuous_if_le (hf.comp continuous_fst) (hg.comp continuous_snd)
    (Circle.exp.continuous.comp hw).continuousOn continuousOn_const agree
  have one (x : X) (y : Y) (h : g y ≤ f x) : F (x,y) = 1 := by
    unfold F
    split
    · exact agree _ (le_antisymm (by assumption) h)
    · rfl
  -- Normalize on the two fixed rows. A putative separation makes the
  -- low slice liftable relative to both rows and the missed slice essential.
  let s := fun y => (g y - g c) / (g d - g c)
  have hs : Continuous s := (hg.sub continuous_const).div_const _
  have sc : s c = 0 := by simp [s]
  have sd : s d = 1 := div_self (sub_pos.mpr hlt).ne'
  let H := fun p : X × Y => F p / Circle.exp (w (p.1,d) * s p.2)
  have hH : Continuous H := hc.div' (Circle.exp.continuous.comp
    ((hw.comp (continuous_fst.prodMk continuous_const)).mul (hs.comp continuous_snd)))
  have fixed (x : X) (z : Y) (hz' : z ∈ ({c,d} : Set Y)) : H (x,z) = 1 := by
    rcases hz' with rfl | h
    · simp [H,sc,one x z (h0.ge.trans (hF x).1)]
    · rw [show z = d from h]
      simp [H,F,sd,(hF x).2.trans h1.le]
  have he := full_turn (v := fun y => 2 * π * s y) (continuous_const.mul hs) c d
    (by simp [sc]) (by simp [sd])
  have bad : Essential {c,d} (fun y => H (a,y)) := by
    have essential : Essential {c,d} (fun y => H (x,y)) := by
      rcases hx with ⟨rfl,hb⟩ | miss
      · have wx : w (x,d) = 2 * π := w1 B hb
        have eq (y : Y) : H (x,y) = Circle.exp (-(2 * π * s y)) := by
          simp [H,one x y ((hG y).2.trans h1.ge),wx,Circle.exp_neg]
        rwa [funext eq]
      -- On a missed fiber w is 2π everywhere f=g. Subtract this
      -- turn on the upper part so the correction glues to zero.
      let v := fun y => if f x ≤ g y then w (x,y) - 2 * π else 0
      have zero (y : Y) (e : f x = g y) : w (x,y) - 2 * π = 0 :=
        sub_eq_zero.mpr (w1 ⟨(x,y),e⟩ (miss _ rfl))
      have cv : Continuous v := continuous_if_le continuous_const hg
        ((hw.comp (continuous_const.prodMk continuous_id)).sub continuous_const).continuousOn
        continuousOn_const zero
      have vc : v c = 0 := by
        unfold v
        split
        · exact zero _ (le_antisymm (by assumption) (h0.ge.trans (hF x).1))
        · rfl
      have vd : v d = w (x,d) - 2 * π := if_pos ((hF x).2.trans h1.le)
      have ev (y : Y) : Circle.exp (v y) = F (x,y) := by
        by_cases h : f x ≤ g y <;> simp [v,F,h,Circle.exp_sub,Circle.exp_two_pi]
      apply (essential_iff_of_correction
        (F := fun y => Circle.exp (-(2 * π * s y))) (G := fun y => H (x,y))
        (l := fun y => v y - v d * s y) (cv.sub (continuous_const.mul hs)) ?_ ?_).mp he
      · intro y
        change Circle.exp (v y - v d * s y) = H (x,y) / Circle.exp (-(2 * π * s y))
        rw [show v y - v d * s y = (v y - w (x,d) * s y) + 2 * π * s y by
          rw [vd]; ring, Circle.exp_add,Circle.exp_sub,ev,Circle.exp_neg,div_inv_eq_mul]
      · intro z hz'
        rcases hz' with rfl | h
        · simp [vc,sc]
        · simp [show z = d from h,sd]
    exact essential_homotopy essential H hH x a (fun _ => rfl) (fun _ => rfl)
      (fun t z hz' => (fixed t z hz').trans (fixed x z hz').symm)
  refine bad ⟨fun y => w (a,y) - w (a,d) * s y,
    (hw.comp (continuous_const.prodMk continuous_id)).sub (continuous_const.mul hs),?_,?_⟩
  · intro y
    simp [H,F,h0.le.trans (hG y).1,Circle.exp_sub]
  · intro z hz'
    rcases hz' with rfl | h
    · simp [w0,sc]
    · simp [show z = d from h,sd]

/-- The equal-value relation between two continua has a compact connected
subset projecting onto both whole spaces. The pairs of minimizing and
maximizing points may be prescribed, even with repeated extrema. -/
theorem match_continua {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (f : X → ℝ) (g : Y → ℝ) (hf : Continuous f) (hg : Continuous g)
    (a b : X) (c d : Y) (h0 : f a = g c) (h1 : f b = g d)
    (hF : ∀ x, f x ∈ Icc (f a) (f b)) (hG : ∀ y, g y ∈ Icc (g c) (g d)) :
    ∃ S : Set (X × Y), IsCompact S ∧ IsConnected S ∧ (a,c) ∈ S ∧ (b,d) ∈ S ∧
      (∀ p ∈ S, f p.1 = g p.2) ∧ (∀ x, ∃ y, (x,y) ∈ S) ∧
      ∀ y, ∃ x, (x,y) ∈ S := by
  obtain ⟨U,hu,cu,ua,ub,eu,xs⟩ := match_first f g hf hg a b c d h0 h1 hF hG
  obtain ⟨V,hv,cv,vc,_,ev,ys⟩ := match_first g f hg hf c d a b h0.symm h1.symm hG hF
  have join : (U ∩ Prod.swap '' V).Nonempty := ⟨(a,c),ua,(c,a),vc,rfl⟩
  refine ⟨U ∪ Prod.swap '' V,hu.union (hv.image continuous_swap),
    cu.union join (cv.image _ continuous_swap.continuousOn),.inl ua,.inl ub,?_,?_,?_⟩
  · rintro p (hp | ⟨q,hq,rfl⟩)
    · exact eu p hp
    · exact (ev q hq).symm
  · intro x
    obtain ⟨y,hy⟩ := xs x
    exact ⟨y,.inl hy⟩
  · intro y
    obtain ⟨x,hx⟩ := ys y
    exact ⟨x,.inr ⟨(y,x),hx,rfl⟩⟩

/-- Mountain climbers in continuum form. The endpoint extrema may be non-strict. -/
theorem equal_height (f g : I → ℝ) (hf : Continuous f) (hg : Continuous g)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (hF : ∀ t, f t ∈ Icc (f 0) (f 1)) (hG : ∀ t, g t ∈ Icc (g 0) (g 1)) :
    ∃ S : Set (I × I), IsCompact S ∧ IsConnected S ∧ (0,0) ∈ S ∧ (1,1) ∈ S ∧
      ∀ p ∈ S, f p.1 = g p.2 := by
  obtain ⟨S,hs,hc,hz,ho,h,_⟩ := match_continua f g hf hg 0 1 0 1 h0 h1 hF hG
  exact ⟨S,hs,hc,hz,ho,h⟩

end SquarePeg.Exchange
