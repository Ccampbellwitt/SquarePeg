import SquarePeg.ArcReturnHeightRecord

/-! A positive equal-residual pair with an endpoint tending to the selected
end of the slab has both endpoints tending there in the longitudinal coordinate. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b j : Bool}

def cutVertex (b : Bool) : Circle := if b then 1 else west

theorem run_nonneg (s : SplitSlab γ) (b : Bool) (v : Circle) : 0 ≤ run b (γ v) := by
  cases b <;> simp [run,(s.bounds v).1,(s.bounds v).2]

theorem run_zero (s : SplitSlab γ) (inj : Function.Injective γ) (b : Bool)
    {v : Circle} (x : run b (γ v) = 0) (y : (γ v).im = 0) : v = cutVertex b := by
  apply inj
  cases b
  · rw [show cutVertex false = west from rfl,s.finish]
    exact Complex.ext (by simp [run] at x; simp; linarith) y
  rw [show cutVertex true = 1 from rfl,s.start]
  exact Complex.ext x y

def sizeAt (b : Bool) (P : ℂ) := max (run b P) |P.im|

theorem size_c (b : Bool) : Continuous (sizeAt b) :=
  (run_c b).max Complex.continuous_im.abs

theorem cut_value (s : SplitSlab γ) (b : Bool) :
    sizeAt b (γ (cutVertex b)) = 0 ∧ toward b (cutVertex b) = 1 := by
  cases b <;> simp [cutVertex,sizeAt,run,toward,px,s.start,s.finish]

/-- Uniform neighborhoods without a choice of inverse parametrization. -/
theorem near_cut (c : Continuous γ) (s : SplitSlab γ) (inj : Function.Injective γ)
    (b : Bool) {d : ℝ} (hd : d < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, sizeAt b (γ w) ≤ δ → d < toward b w := by
  let K := {w : Circle | toward b w ≤ d}
  have ck : IsCompact K := (isClosed_le (toward_c b) continuous_const).isCompact
  by_cases ne : K.Nonempty
  · obtain ⟨w,hw,best⟩ := ck.exists_isMinOn ne ((size_c b).comp c).continuousOn
    have a : 0 < sizeAt b (γ w) := by
      by_contra! bad
      obtain ⟨l,r⟩ := max_le_iff.mp bad
      have e := run_zero s inj b (le_antisymm l (run_nonneg s b w))
        (abs_nonpos_iff.mp r)
      change toward b w ≤ d at hw
      rw [e,(cut_value s b).2] at hw
      exact (not_le.mpr hd) hw
    refine ⟨sizeAt b (γ w)/2,half_pos a,fun v h => ?_⟩
    by_contra! hv
    exact (not_le.mpr (half_lt_self a)) ((best (show v ∈ K from hv)).trans h)
  exact ⟨1,one_pos,fun v _ => lt_of_not_ge fun h => ne ⟨v,h⟩⟩

def topPoint (j : Bool) (p : ℂ × ℂ) := if j then p.2 else p.1
def lowPoint (j : Bool) (p : ℂ × ℂ) := if j then p.1 else p.2

theorem short_pairs (c : Continuous γ) (cr : Continuous ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (o : OpenSlab ρ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (b j : Bool) {r : ℝ} (rp : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U ∈ range γ, ∀ V ∈ range γ, Inner ρ 1 U V →
      run b (topPoint j (third U V,fourth U V)) ≤ run b (topPoint j (U,V)) →
      run b (topPoint j (U,V)) ≤ δ → run b (lowPoint j (U,V)) < r := by
  let P := fun p : ℂ × ℂ => run b (topPoint j p)
  let L := fun p : ℂ × ℂ => run b (lowPoint j p)
  let F := fun p : ℂ × ℂ => third p.1 p.2
  let H := fun p : ℂ × ℂ => fourth p.1 p.2
  let K := (range γ ×ˢ range γ) ∩
    (({p | r ≤ L p} ∩ {p | P (F p,H p) ≤ P p}) ∩
    ({p | 0 ≤ ρ (F p)} ∩ {p | ρ (F p) = ρ (H p)}))
  have cp : Continuous P := by cases j; exact (run_c _).comp continuous_fst; exact (run_c _).comp continuous_snd
  have cl : Continuous L := by cases j; exact (run_c _).comp continuous_snd; exact (run_c _).comp continuous_fst
  have cb : Continuous (fun p : ℂ × ℂ => Complex.I*(p.2-p.1)) :=
    continuous_const.mul (continuous_snd.sub continuous_fst)
  have cf : Continuous F := continuous_fst.add cb
  have ch : Continuous H := continuous_snd.add cb
  have cg := isCompact_range c
  have ck : IsCompact K := (cg.prod cg).inter_right
    (((isClosed_le continuous_const cl).inter (isClosed_le (cp.comp (cf.prodMk ch)) cp)).inter
      ((isClosed_le continuous_const (cr.comp cf)).inter (isClosed_eq (cr.comp cf) (cr.comp ch))))
  have pos (p : ℂ × ℂ) (hp : p ∈ K) : 0 < P p := by
    obtain ⟨⟨u,v⟩,⟨g,l⟩,a,t⟩ := hp
    by_cases e : p.2 = p.1
    · have pl : P p = L p := by simp [P,L,topPoint,lowPoint,e]
      exact pl.symm ▸ rp.trans_le g
    have f := lt_of_le_of_ne a (by
      intro eq
      exact miss (exact_corner u v e ((bd _).mp eq.symm) ((bd _).mp (eq.trans t).symm)))
    apply lt_of_lt_of_le _ l
    cases j
    · exact run_in o f b
    exact run_in o (show 0 < ρ (H p) by rw [← t]; exact f) b
  have get : ∃ δ, 0 < δ ∧ ∀ p ∈ K, δ < P p := by
    by_cases ne : K.Nonempty
    · obtain ⟨p,hp,m⟩ := ck.exists_isMinOn ne cp.continuousOn
      exact ⟨_,half_pos (pos p hp),fun w hw => (half_lt_self (pos p hp)).trans_le (m hw)⟩
    exact ⟨1,one_pos,fun p hp => (ne ⟨p,hp⟩).elim⟩
  obtain ⟨δ,dp,h⟩ := get
  refine ⟨δ,dp,fun U u V v i e t => ?_⟩
  by_contra! a
  have eq : ρ (third U V) = ρ (fourth U V) := by simpa using i.2.2.symm
  exact (not_le.mpr (h (U,V) ⟨⟨u,v⟩,⟨a,e⟩,i.1.le,eq⟩)) t
end SquarePeg.ArcReturn
