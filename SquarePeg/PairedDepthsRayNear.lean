import SquarePeg.PairedDepthsRays
import SquarePeg.PairedDepthsHalfCap

/-! # Localizing a supporting ray by compactness -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Localization
open Set AlignedIncidence

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {O : ℂ} {d e : Circle}

theorem ray_near (s : Setting γ ρ O) (r : Ray γ O d e) {c : ℝ} (lt : c < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : Circle, ∀ a : ℝ, |a| ≤ δ →
      bearing (γ z-O) = d * Circle.exp a → c < nearCoord e z := by
  let F (z : Circle) := bearing (γ z-O)
  have off : O ∉ range γ := fun h => s.inside.ne' ((s.bd _).mpr h)
  have cf : Continuous F := continuous_bearing (s.cont.sub continuous_const)
    (fun z => sub_ne_zero.mpr (fun h => off ⟨z,h⟩))
  let K := {z | nearCoord e z ≤ c}
  have ck : IsCompact K := (isClosed_le (nearCoord_cont e) continuous_const).isCompact
  let G (a : ℝ) := d * Circle.exp a
  have cg : Continuous G := by unfold G; fun_prop
  have op := (ck.image cf).isClosed.isOpen_compl.preimage cg
  have mem : (0 : ℝ) ∈ G ⁻¹' (F '' K)ᶜ := by
    rintro ⟨z,hz,eq⟩
    have ze := r.unique z (by simpa [G,F] using eq)
    change nearCoord e z ≤ c at hz
    rw [(nearCoord_one e z).mpr ze] at hz
    exact not_le_of_gt lt hz
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp op 0 mem
  refine ⟨ε/2,half_pos pos,fun z a ha eq => lt_of_not_ge fun hz => ?_⟩
  have ball : a ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact ha.trans_lt (half_lt_self pos)
  exact sub ball ⟨z,hz,eq⟩

private theorem bound_away {K : Set Circle} (ck : IsCompact K) (off : e ∉ K) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K, nearCoord e z ≤ b := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1/2,by norm_num,by simp [h]⟩
  obtain ⟨x,hx,m⟩ := ck.exists_isMaxOn h (nearCoord_cont e).continuousOn
  have lt := lt_of_le_of_ne (nearCoord_le e x)
    (fun eq => off (((nearCoord_one e x).mp eq) ▸ hx))
  obtain ⟨b,hb,bt⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num) lt)
  exact ⟨b,⟨(max_lt_iff.mp hb).1,bt⟩,fun _ hz => (m hz).trans (max_lt_iff.mp hb).2.le⟩

theorem cap_near {e : Circle} {U : Set Circle} (op : IsOpen U) (mem : e ∈ U) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∀ z, c < nearCoord e z → z ∈ U := by
  obtain ⟨b,hb,f⟩ := bound_away (e := e) op.isClosed_compl.isCompact (fun h => h mem)
  exact ⟨b,hb,fun z hz => by_contra fun h => not_le_of_gt hz (f z h)⟩

theorem far_bound {e : Circle} {K : Set PairSpace} (ck : IsCompact K)
    (off : ∀ p ∈ K, p.1 ≠ e ∧ p.2 ≠ e) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ p ∈ K, nearCoord e p.1 ≤ b ∧ nearCoord e p.2 ≤ b := by
  have h := (ck.image continuous_fst).union (ck.image continuous_snd)
  have ne : e ∉ Prod.fst '' K ∪ Prod.snd '' K := by
    rintro (⟨p,hp,eq⟩ | ⟨p,hp,eq⟩)
    · exact (off p hp).1 eq
    · exact (off p hp).2 eq
  obtain ⟨b,hb,f⟩ := bound_away h ne
  exact ⟨b,hb,fun p hp => ⟨f _ (.inl ⟨p,hp,rfl⟩),f _ (.inr ⟨p,hp,rfl⟩)⟩⟩

end SquarePeg.ArcReturn.PairedDepths.Localization
end
