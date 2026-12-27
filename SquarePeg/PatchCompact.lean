import SquarePeg.LongSweep

/-!
# Compact physical bands in a fixed closed parameter patch

The boundary of weak parameter order is disjoint from the midpoint
locus once the first side has a positive lower bound and the patch
is shorter than one period. This allows the continuous turn labels
to be imposed after taking the compact image of the parameter box.
-/

noncomputable section
namespace SquarePeg.PatchCompact
open Set ChartBundle InvariantFour TurnLabels PrincipalRays

variable {γ : ℝ → ℂ} {t r : ℝ} {q : Four}

def ClosedPatch (γ : ℝ → ℂ) (t r : ℝ) (q : Four) : Prop :=
  ∃ a b d c : ℝ, t-r ≤ a ∧ c ≤ t+r ∧ a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧
    q = ((γ a,γ b),(γ d,γ c))

theorem ordered (h : ClosedPatch γ t r q) : Ordered γ q := by
  obtain ⟨a,b,d,c,_,_,l,j,k,u,e⟩ := h
  exact ⟨a,b,d,c,l,j,k,u,e⟩

theorem of_patch (h : LongSweep.Patch γ t r q) : ClosedPatch γ t r q := by
  obtain ⟨a,b,d,c,l,u,e⟩ := h
  exact ⟨a,b,d,c,l.le,u.le,e⟩

theorem patch {s : ℝ} (h : ClosedPatch γ t r q) (hrs : r < s) :
    LongSweep.Patch γ t s q := by
  obtain ⟨a,b,d,c,l,u,e⟩ := h
  exact ⟨a,b,d,c,by linarith,by linarith,e⟩

private def weak (γ : ℝ → ℂ) (t r : ℝ) (q : Four) : Prop :=
  ∃ a b d c : ℝ, t-r ≤ a ∧ c ≤ t+r ∧ a ≤ b ∧ b ≤ d ∧ d ≤ c ∧
    q = ((γ a,γ b),(γ d,γ c))

private theorem compact_weak (D : ChartData γ) (t r : ℝ) :
    IsCompact {q | weak γ t r q} := by
  let J := Icc (t-r) (t+r)
  let K := (J ×ˢ J) ×ˢ (J ×ˢ J)
  let W := {x : (ℝ × ℝ) × (ℝ × ℝ) | x.1.1 ≤ x.1.2 ∧ x.1.2 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2}
  let F := fun x : (ℝ × ℝ) × (ℝ × ℝ) => ((γ x.1.1,γ x.1.2),(γ x.2.1,γ x.2.2))
  have cj : IsCompact J := isCompact_Icc
  have ck : IsCompact K := (cj.prod cj).prod (cj.prod cj)
  have cw : IsClosed W := by
    have a : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.1) := by fun_prop
    have b : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.1.2) := by fun_prop
    have d : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.1) := by fun_prop
    have c : Continuous (fun x : (ℝ × ℝ) × (ℝ × ℝ) => x.2.2) := by fun_prop
    exact (isClosed_le a b).inter ((isClosed_le b d).inter (isClosed_le d c))
  have cf : Continuous F := by
    have := D.cont
    unfold F
    fun_prop
  have he : {q | weak γ t r q} = F '' (K ∩ W) := by
    ext q
    constructor
    · rintro ⟨a,b,d,c,l,u,i,j,k,e⟩
      refine ⟨((a,b),(d,c)),⟨?_,i,j,k⟩,e.symm⟩
      exact ⟨⟨⟨l,i.trans (j.trans (k.trans u))⟩,l.trans i,j.trans (k.trans u)⟩,
        ⟨(l.trans i).trans j,k.trans u⟩,((l.trans i).trans j).trans k,u⟩
    · rintro ⟨⟨⟨a,b⟩,d,c⟩,⟨h,i,j,k⟩,e⟩
      exact ⟨a,b,d,c,h.1.1.1,h.2.2.2,i,j,k,e.symm⟩
  rw [he]
  exact (ck.inter_right cw).image cf

private theorem strict (D : ChartData γ) (hr : r < 1/4) (h : weak γ t r q)
    (hp : Midpoint q) (hs : 0 < PhysicalLevel.side q) : ClosedPatch γ t r q := by
  obtain ⟨a,b,d,c,l,u,i,j,k,rfl⟩ := h
  change 0 < ‖γ b - γ a‖ at hs
  have ne := sub_ne_zero.mp (norm_pos_iff.mp hs)
  have ab := i.lt_of_ne (fun e => ne (congrArg γ e.symm))
  have ac : c < a+1 := by linarith
  change γ b + γ c - γ a - γ d = 0 at hp
  refine ⟨a,b,d,c,l,u,ab,j.lt_of_ne ?_,k.lt_of_ne ?_,ac,rfl⟩
  · rintro rfl
    apply D.inj a c (ab.trans_le k) ac
    linear_combination -hp
  · rintro rfl
    apply ne
    linear_combination hp

theorem compact (D : ChartData γ) {t r m M : ℝ} (hr : r < 1/4) (hm : 0 < m) :
    IsCompact {q : Four | ClosedPatch γ t r q ∧ LongSweep.Allowed D q ∧
      PhysicalLevel.side q ∈ Icc m M} := by
  let K := {q : Four | weak γ t r q ∧ Midpoint q ∧ ‖side (rot q)‖ ≤ ‖side q‖ ∧
    PhysicalLevel.side q ∈ Icc m M}
  have cp : IsClosed {q : Four | Midpoint q} := by
    unfold Midpoint
    exact isClosed_eq (by fun_prop) continuous_const
  have cs : Continuous side := by unfold side; fun_prop
  have cl : Continuous PhysicalLevel.side := cs.norm
  have ck : IsCompact K := (compact_weak D t r).inter_right (cp.inter
    ((isClosed_le (cs.comp continuous_rot).norm cs.norm).inter (isClosed_Icc.preimage cl)))
  have hq (q) (h : q ∈ K) : ClosedPatch γ t r q :=
    strict D hr h.1 h.2.1 (hm.trans_le h.2.2.2.1)
  have hc : ContinuousOn (labels D) K :=
    (continuous_labels D).mono (fun q h => ordered (hq q h))
  have he : {q : Four | ClosedPatch γ t r q ∧ LongSweep.Allowed D q ∧
      PhysicalLevel.side q ∈ Icc m M} = {q ∈ K | labels D q = (0,0)} := by
    ext q
    constructor
    · rintro ⟨⟨a,b,d,c,l,u,i,j,k,_,e⟩,⟨_,hp,hl,hs⟩,hm'⟩
      exact ⟨⟨⟨a,b,d,c,l,u,i.le,j.le,k.le,e⟩,hp,hs,hm'⟩,hl⟩
    · rintro ⟨h,hl⟩
      exact ⟨hq q h,⟨ordered (hq q h),h.2.1,hl,h.2.2.1⟩,h.2.2.2⟩
  rw [he]
  exact ck.of_isClosed_subset (ck.isClosed.isClosed_eq hc continuousOn_const) (fun _ h => h.1)

end SquarePeg.PatchCompact
end
