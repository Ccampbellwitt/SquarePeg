import SquarePeg.PairedDepthsTerrain

/-! A common strict lower bound on the ends, a rail and the selected segments. -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Set

structure Margins (U : Vec → ℝ) (D : Vec → Vec) (b c : ℝ) : Prop where
  railPos : 0 < b
  railLt : b < 1
  pos : 0 < c
  ends : ∀ x ∈ domain, x 2 = 0 ∨ x 2 = 1 → c < U x
  rail : ∀ x ∈ domain, x 0 = 1 → x 1 = b → c < U x
  segment : ∀ x ∈ domain, x 0 = 1 → Tangent D x → 0 < D x 0 →
    b < x 1 ∧ ∀ u ∈ Icc b (x 1), c < U (change x 1 u)

private theorem margin {s : Set Vec} (hs : IsCompact s) {f : Vec → ℝ}
    (cf : Continuous f) (pos : ∀ x ∈ s, 0 < f x) :
    ∃ c > (0 : ℝ), ∀ x ∈ s, c < f x := by
  by_cases ne : s.Nonempty
  · obtain ⟨x,hx,low⟩ := hs.exists_isMinOn ne cf.continuousOn
    exact ⟨f x / 2, half_pos (pos x hx), fun y hy =>
      (half_lt_self (pos x hx)).trans_le (low hy)⟩
  exact ⟨1,one_pos,fun x hx => (ne ⟨x,hx⟩).elim⟩

theorem margins_of_not_failed {U : Vec → ℝ} {D : Vec → Vec} {m : Vec → ℝ}
    (reg : RegularBox U D) (sel : Selected D m)
    (rails : ∀ η : ℝ, 0 < η → ∃ b ∈ Ioo 0 (min η 1), Rail U b)
    (neg : ¬ Failed U D) : ∃ b c, Margins U D b c := by
  let K := domain ∩ {x : Vec | x 0 = 1 ∧ Tangent D x ∧ 0 ≤ m x}
  have ck : IsCompact K := by
    apply domain_compact.inter_right
    simp only [Tangent, setOf_and]
    exact (isClosed_eq (continuous_apply _) continuous_const).inter
      (((isClosed_eq ((continuous_apply _).comp reg.slopes) continuous_const).inter
        (isClosed_eq ((continuous_apply _).comp reg.slopes) continuous_const)).inter
        (isClosed_le continuous_const sel.cont))
  obtain ⟨η,hη,low⟩ := margin ck (continuous_apply 1)
    (fun x hx => (sel.inside x hx.1 hx.2.2.2).2.1.1)
  obtain ⟨b,⟨hb,hb'⟩,rail⟩ := rails η hη
  let E := domain ∩ {x : Vec | x 2 = 0 ∨ x 2 = 1}
  let R := domain ∩ {x : Vec | x 0 = 1 ∧ x 1 = b}
  let P := (K ×ˢ Icc b (1 : ℝ)) ∩ {p : Vec × ℝ | p.2 ≤ p.1 1}
  have ce : IsCompact E := domain_compact.inter_right
    ((isClosed_eq (continuous_apply _) continuous_const).union
      (isClosed_eq (continuous_apply _) continuous_const))
  have cr : IsCompact R := domain_compact.inter_right
    ((isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const))
  have cp : IsCompact P := (ck.prod isCompact_Icc).inter_right
    (isClosed_le continuous_snd ((continuous_apply _).comp continuous_fst))
  obtain ⟨c,hc,lower⟩ := margin ((ce.union cr).union (cp.image (change_cont 1))) reg.cont
    (by
      rintro x ((e|r)|⟨⟨y,u⟩,⟨⟨⟨hy,top,tan,mask⟩,hu⟩,le⟩,rfl⟩)
      · rcases e.2 with l|r
        · exact (reg.left x e.1 l).1
        exact (reg.right x e.1 r).1
      · exact rail x r.1 r.2.1 r.2.2
      · exact lt_of_not_ge fun bad => neg ⟨y,hy,top,tan,
          (sel.inside y hy mask).2.2.2,u,⟨hb.trans_le hu.1,le⟩,bad⟩)
  refine ⟨b,c,hb,(lt_min_iff.mp hb').2,hc,?_,?_,?_⟩
  · exact fun x hx e => lower x (.inl (.inl ⟨hx,e⟩))
  · exact fun x hx t e => lower x (.inl (.inr ⟨hx,t,e⟩))
  intro x hx top tan d
  have mem : x ∈ K := ⟨hx,top,tan,(sel.full x hx top tan d).le⟩
  refine ⟨(lt_min_iff.mp hb').1.trans (low x mem),?_⟩
  intro u hu
  exact lower _ (.inr ⟨(x,u),⟨⟨mem,hu.1,hu.2.trans (hx 1).2⟩,hu.2⟩,rfl⟩)

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
