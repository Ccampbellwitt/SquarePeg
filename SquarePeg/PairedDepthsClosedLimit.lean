import SquarePeg.PairedDepthsSwitch

/-! A connected crossing persists at the zero parameter for closed families. -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {X : Type*} [MetricSpace X] {K : Set X}

/-- A closed obstruction on a compact band which misses zero stays away from zero. -/
private theorem avoid_near_zero (ck : IsCompact K) {F : Set (ℝ × X)}
    (cf : IsClosed F) (miss : ∀ x ∈ K, (0,x) ∉ F) :
    ∃ d > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) d, ∀ x ∈ K, (ε,x) ∉ F := by
  have cc := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod ck).inter_right cf).image
    continuous_fst
  obtain ⟨r,hr,ball⟩ := Metric.isOpen_iff.mp cc.isClosed.isOpen_compl 0 (by
    rintro ⟨⟨e,x⟩,⟨⟨_,hx⟩,hf⟩,eq⟩
    change e = 0 at eq
    subst e
    exact miss x hx hf)
  refine ⟨min r 1, lt_min hr one_pos, ?_⟩
  rintro e ⟨he,lt⟩ x hx hf
  obtain ⟨l,u⟩ := lt_min_iff.mp lt
  have mem : e ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos he] using l
  exact ball mem ⟨(e,x),⟨⟨⟨he.le,u.le⟩,hx⟩,hf⟩,rfl⟩

theorem compact_connected_limit (ck : IsCompact K) (Z A B : ℝ → Set X)
    (cz : IsClosed {p : ℝ × X | p.2 ∈ Z p.1})
    (ca : IsClosed {p : ℝ × X | p.2 ∈ A p.1})
    (cb : IsClosed {p : ℝ × X | p.2 ∈ B p.1})
    (many : ∀ d > (0 : ℝ), ∃ ε ∈ Ioo (0 : ℝ) d, ∃ C ⊆ K ∩ Z ε,
      IsCompact C ∧ IsConnected C ∧ (C ∩ A ε).Nonempty ∧ (C ∩ B ε).Nonempty) :
    ∃ C ⊆ K ∩ Z 0, IsCompact C ∧ IsConnected C ∧
      (C ∩ A 0).Nonempty ∧ (C ∩ B 0).Nonempty := by
  classical
  by_contra no
  let S := K ∩ Z 0
  have ks : IsCompact S := ck.inter_right
    (cz.preimage (show Continuous (fun x : X => ((0 : ℝ),x)) by fun_prop))
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp ks
  have c : Continuous (fun x : S => ((0 : ℝ),x.val)) := by fun_prop
  obtain ⟨V,hv,vl,vr⟩ :=
    (OuterArc.clopen_separation_iff (ca.preimage c) (cb.preimage c)).mpr (by
      intro x hx
      apply disjoint_left.mpr
      intro y hy hr
      refine no ⟨Subtype.val '' connectedComponent x,?_,
        isClosed_connectedComponent.isCompact.image continuous_subtype_val,
        isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,
        ⟨x.val,⟨x,mem_connectedComponent,rfl⟩,hx⟩,⟨y.val,⟨y,hy,rfl⟩,hr⟩⟩
      rintro _ ⟨z,_,rfl⟩
      exact z.property)
  have apart : Disjoint (Subtype.val '' V : Set X) (Subtype.val '' Vᶜ) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((Subtype.ext e : y=x).symm ▸ hx)
  obtain ⟨U,W,ou,ow,lu,rw',dis⟩ := normal_separation
    (hv.isClosed.isCompact.image continuous_subtype_val).isClosed
    (hv.compl.isClosed.isCompact.image continuous_subtype_val).isClosed apart
  obtain ⟨d,hd,avoid⟩ := avoid_near_zero ck (cz.inter
    ((((ou.union ow).isClosed_compl.preimage continuous_snd).union
      (ca.inter (ou.isClosed_compl.preimage continuous_snd))).union
      (cb.inter (ow.isClosed_compl.preimage continuous_snd)))) (by
        rintro x hx ⟨hz,bad⟩
        let z : S := ⟨x,hx,hz⟩
        rcases bad with (out|⟨ha,nu⟩)|⟨hb,nw⟩
        · apply out
          by_cases h : z ∈ V
          · exact Or.inl (lu ⟨z,h,rfl⟩)
          exact Or.inr (rw' ⟨z,h,rfl⟩)
        · exact nu (lu ⟨z,vl ha,rfl⟩)
        exact nw (rw' ⟨z,fun h => disjoint_left.mp vr h hb,rfl⟩))
  obtain ⟨e,he,C,sub,_,con,⟨x,hx,ax⟩,⟨y,hy,by'⟩⟩ := many d hd
  obtain ⟨z,_,zu,zw⟩ := con.2 U W ou ow
    (fun p hp => by
      by_contra bad
      exact avoid e he p (sub hp).1 ⟨(sub hp).2,Or.inl (Or.inl bad)⟩)
    ⟨x,hx,by
      by_contra bad
      exact avoid e he x (sub hx).1 ⟨(sub hx).2,Or.inl (Or.inr ⟨ax,bad⟩)⟩⟩
    ⟨y,hy,by
      by_contra bad
      exact avoid e he y (sub hy).1 ⟨(sub hy).2,Or.inr ⟨by',bad⟩⟩⟩
  exact disjoint_left.mp dis zu zw

end SquarePeg.ArcReturn.PairedDepths
end
