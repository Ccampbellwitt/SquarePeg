import SquarePeg.ReturnSides
import SquarePeg.ClopenSupport

/-! A family of triangles is iterated over one fixed interval of
last marks. The comparison passages and tangent disk are geometric inputs. -/
noncomputable section
namespace SquarePeg.ReturnIteration
open Set LocalDegree

/-- Keep one component meeting the starting path and every specified
comparison. The index on each clopen selection is the same on all paths. -/
theorem separator {T : Type*} [MetricSpace T] [CompactSpace T]
    {J : Type*} (w : Weight T ℤ) (nz : w.val univ ≠ 0)
    (start : Set T) (cs : IsClosed start) (test : J → Set T)
    (ct : ∀ j, IsClosed (test j))
    (zero : ∀ V, IsClopen V → Disjoint V start → w.val V = 0)
    (transfer : ∀ j V, IsClopen V → Disjoint V (test j) → w.val V = 0) :
    ∃ S : Set T, IsCompact S ∧ IsConnected S ∧ (S ∩ start).Nonempty ∧
      ∀ j, (S ∩ test j).Nonempty := by
  obtain ⟨x,_,hx⟩ := w.supported_piece isClopen_univ nz
  exact ⟨connectedComponent x,isClosed_connectedComponent.isCompact,
    isConnected_connectedComponent,w.meets hx cs zero,
    fun j => w.meets hx (ct j) (transfer j)⟩

/-- If BC has nonvanishing parameter gap then AB has a uniform
positive parameter gap. No Lipschitz estimate on the chart is used. -/
theorem advance (κ : ℝ) {γ : ℝ → ℂ} {l h ε : ℝ} (cg : Continuous γ)
    (inj : InjOn γ (Icc l h)) (pe : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ a b c : ℝ, l ≤ a → a ≤ b → b ≤ c → c ≤ h →
      ε ≤ c-b → κ * ‖γ b - γ a‖^2 = ‖γ c - γ b‖^2 → d ≤ b-a := by
  let J := Icc l h
  let S := {p : ℝ × ℝ × ℝ | p ∈ J ×ˢ (J ×ˢ J) ∧ p.1 ≤ p.2.1 ∧
    ε ≤ p.2.2 - p.2.1 ∧
    κ * ‖γ p.2.1 - γ p.1‖^2 = ‖γ p.2.2 - γ p.2.1‖^2}
  have c₁ : Continuous (fun p : ℝ × ℝ × ℝ => p.1) := continuous_fst
  have c₂ : Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) := continuous_fst.comp continuous_snd
  have c₃ : Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) := continuous_snd.comp continuous_snd
  have cl : Continuous (fun p : ℝ × ℝ × ℝ => κ * ‖γ p.2.1 - γ p.1‖^2) := by fun_prop
  have cr : Continuous (fun p : ℝ × ℝ × ℝ => ‖γ p.2.2 - γ p.2.1‖^2) := by fun_prop
  have box : IsCompact (J ×ˢ (J ×ˢ J)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have ce : Continuous (fun _ : ℝ × ℝ × ℝ => ε) := continuous_const
  have k : IsCompact S := box.inter_right ((isClosed_le c₁ c₂).inter
    ((isClosed_le ce (c₃.sub c₂)).inter (isClosed_eq cl cr)))
  have make (a b c : ℝ) (la : l ≤ a) (ab : a ≤ b) (bc : b ≤ c) (ch : c ≤ h)
      (gap : ε ≤ c-b) (eq : κ * ‖γ b - γ a‖^2 = ‖γ c - γ b‖^2) : (a,b,c) ∈ S :=
    ⟨⟨⟨la,ab.trans (bc.trans ch)⟩,⟨la.trans ab,bc.trans ch⟩,(la.trans ab).trans bc,ch⟩,
      ab,gap,eq⟩
  by_cases ne : S.Nonempty
  · let f := fun p : ℝ × ℝ × ℝ => p.2.1 - p.1
    obtain ⟨p,hp,mp⟩ := k.exists_isMinOn ne
      (show Continuous f by unfold f; fun_prop).continuousOn
    refine ⟨f p,?_,fun a b c la ab bc ch gap eq => mp (make a b c la ab bc ch gap eq)⟩
    rcases hp with ⟨⟨_,hb,hc⟩,ab,gap,eq⟩
    change 0 < p.2.1 - p.1
    apply sub_pos.mpr
    apply lt_of_le_of_ne ab
    intro same
    rw [same,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at eq
    have diff : γ p.2.2 ≠ γ p.2.1 :=
      fun e => (sub_pos.mp (pe.trans_le gap)).ne' (inj hc hb e)
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr diff))]
  exact ⟨1,one_pos,fun a b c la ab bc ch gap eq =>
    False.elim (ne ⟨_,make a b c la ab bc ch gap eq⟩)⟩

variable {T : Type*} [TopologicalSpace T] {a b c : T → ℝ}
  {K : Set T} {u v x η : ℝ}

/-- Every connected passage spanning the same two C values has a
gap bounded below somewhere, even if it never reaches B = x. -/
theorem wide_member (k : IsConnected K) (cb : Continuous b)
    (order : ∀ t ∈ K, b t < c t) (lo : u ∈ c '' K) (hi : v ∈ c '' K)
    (ux : u < x)
    (disk : ∀ t ∈ K, b t = x → η ≤ c t - b t) :
    ∃ t ∈ K, min η (v-x) ≤ c t - b t := by
  obtain ⟨p,hp,cp⟩ := lo
  obtain ⟨q,hq,cq⟩ := hi
  by_cases h : b q ≤ x
  · exact ⟨q,hq,(min_le_right _ _).trans (by linarith)⟩
  obtain ⟨t,ht,xt⟩ := k.isPreconnected.intermediate_value hp hq cb.continuousOn
    (show x ∈ Icc (b p) (b q) from
      ⟨(order p hp).le.trans (cp.le.trans ux.le),le_of_not_ge h⟩)
  exact ⟨_,ht,(min_le_left _ _).trans (disk _ ht xt)⟩

/-- Each new triangle has a predecessor with the same C and
with B no later than the new A. -/
def Reset (a b c : T → ℝ) (K L : Set T) : Prop :=
  ∀ t ∈ L, ∃ s ∈ K, c s = c t ∧ b s ≤ a t

omit [TopologicalSpace T] in
theorem compose_reset {U : Type*} {R : Set U} {L : Set T}
    {ar br cr : U → ℝ}
    (diag : ∀ r ∈ R, ∃ s ∈ K, c s = cr r ∧ b s < br r)
    (middle : ∀ r ∈ R, br r < ar r)
    (side : ∀ t ∈ L, ∃ r ∈ R, cr r = c t ∧ ar r < a t) :
    Reset a b c K L := by
  intro t ht
  obtain ⟨r,hr,e,h⟩ := side t ht
  obtain ⟨s,hs,f,g⟩ := diag r hr
  exact ⟨s,hs,f.trans e,(g.trans ((middle _ hr).trans h)).le⟩

/-- A finite number of comparisons contradicts a single protected observer. -/
theorem no_iteration (κ : ℝ) {γ : ℝ → ℂ} {l h : ℝ} (cg : Continuous γ)
    (inj : InjOn γ (Icc l h)) (cb : Continuous b) (ux : u < x) (xv : x < v)
    (pe : 0 < η) (P : Set T → Prop) (base : P K)
    (span : ∀ L, P L → IsConnected L ∧ u ∈ c '' L ∧ v ∈ c '' L)
    (bounds : ∀ L, P L → ∀ t ∈ L, l ≤ a t ∧ a t ≤ b t ∧ b t < c t ∧ c t ≤ h)
    (shape : ∀ L, P L → ∀ t ∈ L, κ * ‖γ (b t) - γ (a t)‖^2 =
      ‖γ (c t) - γ (b t)‖^2)
    (disk : ∀ L, P L → ∀ t ∈ L, b t = x → η ≤ c t - b t)
    (step : ∀ L, P L → ∃ M, P M ∧ Reset a b c L M) : False := by
  let ε := min η (v-x)
  have e : 0 < ε := lt_min pe (sub_pos.mpr xv)
  obtain ⟨d,pd,move⟩ := advance κ cg inj e
  have finite (n : ℕ) : ∃ L, P L ∧
      ∀ t ∈ L, ε ≤ c t - b t → c t - b t + n*d ≤ h-l := by
    induction n with
    | zero =>
      refine ⟨K,base,?_⟩
      intro t ht _
      obtain ⟨la,ab,_,ch⟩ := bounds K base t ht
      simp only [Nat.cast_zero,zero_mul,add_zero]
      linarith
    | succ n ih =>
      obtain ⟨L,hL,lim⟩ := ih
      obtain ⟨M,hM,nextStep⟩ := step L hL
      refine ⟨M,hM,?_⟩
      intro t ht gap
      obtain ⟨s,hs,ec,ba⟩ := nextStep t ht
      obtain ⟨la,ab,bc,ch⟩ := bounds M hM t ht
      have inc := move _ _ _ la ab bc.le ch gap (shape M hM t ht)
      have prev := lim s hs (by linarith)
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((h-l)/d)
  obtain ⟨L,hL,lim⟩ := finite n
  obtain ⟨conn,lo,hi⟩ := span L hL
  obtain ⟨t,ht,wide⟩ := wide_member conn cb
    (fun s hs => (bounds L hL s hs).2.2.1) lo hi ux (disk L hL)
  have far := (div_lt_iff₀ pd).mp hn
  have small := lim t ht wide
  change ε ≤ c t - b t at wide
  linarith

end SquarePeg.ReturnIteration
end
