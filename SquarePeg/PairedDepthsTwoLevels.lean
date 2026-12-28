import SquarePeg.PairedDepthsSeparation

/-!
# Two ordered crossings over a connected parameter set

First retain a continuum of hits of the second level. Starting from
the left endpoint and stopping at those hits, apply the same result
again. Neither step selects a continuous root.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

theorem ordered_levels {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    {G : X × I → ℝ} (cg : Continuous G) {a b : ℝ} (lt : a < b)
    (left : ∀ x, G (x,0) < a) (right : ∀ x, b < G (x,1)) :
    ∃ K : Set (X × I × I), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, p.2.1 < p.2.2 ∧ G (p.1,p.2.1) = a ∧ G (p.1,p.2.2) = b) ∧
      ∀ x : X, ∃ u v : I, (x,u,v) ∈ K := by
  obtain ⟨H,kh,nh,hits,onto⟩ := Exchange.continuum_projection
    (fun p => G p - b) (cg.sub continuous_const) 0 1
    (fun x => sub_neg.mpr ((left x).trans lt)) (fun x => sub_pos.mpr (right x))
  haveI : CompactSpace H := isCompact_iff_compactSpace.mp kh
  haveI : ConnectedSpace H := isConnected_iff_connectedSpace.mp nh
  let J := fun p : H × I => (p.1.val.1,p.1.val.2*p.2)
  have cp : Continuous (fun p : H × I => p.1.val) := continuous_subtype_val.comp continuous_fst
  have cm : Continuous (fun p : H × I => p.1.val.2*p.2) :=
    ((continuous_subtype_val.comp cp.snd).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have cj : Continuous J := cp.fst.prodMk cm
  have endpt (p : H) : G p.val = b := sub_eq_zero.mp (hits _ p.property)
  have l (p : H) : G (J (p,0)) - a < 0 := by simpa [J] using left p.val.1
  have r (p : H) : 0 < G (J (p,1)) - a := by
    simp only [J,mul_one,Prod.mk.eta,endpt]
    exact sub_pos.mpr lt
  obtain ⟨S,ks,ns,hit,surj⟩ := Exchange.continuum_projection
    (fun p => G (J p) - a) ((cg.comp cj).sub continuous_const) 0 1 l r
  let z := fun p : H × I => (p.1.val.1,p.1.val.2*p.2,p.1.val.2)
  have cz : Continuous z := cp.fst.prodMk (cm.prodMk cp.snd)
  refine ⟨z '' S,ks.image cz,ns.image z cz.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    have e : G (p.1.val.1,p.1.val.2*p.2) = a := sub_eq_zero.mp (hit p hp)
    refine ⟨lt_of_le_of_ne unitInterval.mul_le_left ?_,e,endpt p.1⟩
    intro he
    change p.1.val.2*p.2 = p.1.val.2 at he
    rw [he,Prod.mk.eta,endpt] at e
    exact lt.ne e.symm
  intro x
  obtain ⟨v,hv⟩ := onto x
  obtain ⟨u,hu⟩ := surj ⟨(x,v),hv⟩
  exact ⟨v*u,v,_,hu,rfl⟩

variable {f g : ℝ → ℝ} {s t L : ℝ}

/-- A uniform floor at a single cut, including a possibly empty fiber. -/
theorem negative_floor (hf : InCone f) (hg : InCone g) (cf : Continuous f)
    (cg : Continuous g) (tp : 0 < t) (L : ℝ) :
    ∃ m > (0:ℝ), ∀ s ∈ Icc 0 L, leftChange f s t (f s+g t) ≤ 0 →
      rightChange g s t (f s+g t) ≤ 0 →
      m ≤ s-(f s+g t) ∧ m ≤ t-(f s+g t) := by
  let A := fun y => leftChange f y t (f y+g t)
  let B := fun y => rightChange g y t (f y+g t)
  let M := fun y => min y t - (f y+g t)
  have ca : Continuous A := by unfold A leftChange; fun_prop
  have cb : Continuous B := by unfold B rightChange; fun_prop
  have cm : Continuous M := by unfold M; fun_prop
  have kc : IsCompact (Icc 0 L ∩ {y | A y ≤ 0} ∩ {y | B y ≤ 0}) :=
    (isCompact_Icc.inter_right (isClosed_le ca continuous_const)).inter_right
      (isClosed_le cb continuous_const)
  obtain ⟨m,mp,lo⟩ := kc.exists_forall_le' cm.continuousOn (a := (0:ℝ))
    (fun y hy => sub_pos.mpr (genuine_negative hf hg
      (add_pos_of_nonneg_of_pos (nonnegative_height hf y) (hg.2 _ tp).1) hy.1.2 hy.2))
  refine ⟨m,mp,?_⟩
  intro y hy a b
  have i : m ≤ min y t - (f y+g t) := lo y ⟨⟨hy,a⟩,b⟩
  exact ⟨by linarith [min_le_left y t],by linarith [min_le_right y t]⟩

end SquarePeg.ArcReturn.PairedDepths
end
