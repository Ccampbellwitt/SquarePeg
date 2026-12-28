import SquarePeg.ArcReturnSlabLimits

/-! Every sufficiently close parameter on either arm of one end is used.
No regularity or selected path on the configuration set. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {b : Bool} {m z : Circle}

theorem toward_abs (b : Bool) (z : Circle) (n : py z ≠ 0) :
    |toward b z| < 1 := by
  have h := unit_eq z
  have p := mul_self_pos.mpr n
  have a : |px z| < 1 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  cases b <;> simpa [toward] using a

theorem across_eq {a v : Circle} (t : toward b a = toward b v)
    (agree : (0 < across b a ∧ 0 < across b v) ∨ (across b a < 0 ∧ across b v < 0)) :
    a = v := by
  have x : px a = px v := by cases b <;> simpa [toward] using t
  have h := unit_eq a
  rw [x] at h
  have y : across b a * across b a = across b v * across b v := by
    have p : py a * py a = py v * py v := by linarith [unit_eq v]
    cases b <;> simpa [across] using p
  have e : across b a = across b v := by
    have f : (across b a - across b v)*(across b a + across b v) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right (by
      rcases agree with g|g <;> linarith [g.1,g.2]))
  have j : py a = py v := by cases b <;> simpa [across] using e
  exact Circle.ext (Complex.ext x j)

def UsedNear (γ : Circle → ℂ) (ρ : ℂ → ℝ) (k : ℝ) (b : Bool) (w : Circle) :=
  ∃ p : Circle × Circle, Directed b p ∧ Inner ρ k (γ p.1) (γ p.2) ∧ (p.1 = w ∨ p.2 = w)

theorem Reaches.uses (h : Reaches γ ρ k b m z) {w : Circle}
    (n : py w ≠ 0) (l : |toward b m| < toward b w) :
    UsedNear γ ρ k b w := by
  have u := (le_abs_self _).trans_lt (toward_abs b w n)
  let F := fun p : Circle × Circle × Circle => |toward b p.1|
  let G := fun p : Circle × Circle × Circle => min (toward b p.2.1) (toward b p.2.2)
  have cf : Continuous F := ((toward_c b).comp continuous_fst).abs
  have cg : Continuous G :=
    ((toward_c b).comp (continuous_fst.comp continuous_snd)).min
      ((toward_c b).comp (continuous_snd.comp continuous_snd))
  have ev : ∀ᶠ p in 𝓝 (m,z,z), F p < toward b w ∧ toward b w < G p :=
    ((isOpen_lt cf continuous_const).eventually_mem l).and
      ((isOpen_lt continuous_const cg).eventually_mem (show toward b w < G (m,z,z) by
        unfold G; simp only [h.end_value,min_self]; exact u))
  obtain ⟨a,v,r,K,ok,i,j,lo,hi⟩ := h.choose ev
  have am : toward b (rot a (1/2)) = -toward b a := by
    have b' : px (rot a (1/2)) = -px a := by rw [px,opposite,Complex.neg_re]; rfl
    unfold toward; rw [b']; split <;> rfl
  have p : |toward b a| < toward b w := lo
  obtain ⟨u1,u2⟩ := lt_min_iff.mp (show toward b w < min (toward b v) (toward b (rot v r)) from hi)
  have ne : across b w ≠ 0 := by cases b <;> simpa [across] using n
  rcases lt_or_gt_of_ne ne with q|q
  · obtain ⟨d,hd,e⟩ := ok.1.isPreconnected.intermediate_value i j
      ((toward_c b).comp continuous_snd).continuousOn
      (show toward b w ∈ Icc (toward b (rot a (1/2))) (toward b (rot v r)) from
        ⟨by rw [am]; exact (neg_le_abs _).trans p.le,u2.le⟩)
    obtain ⟨t,f,_⟩ := ok.2 d hd
    exact ⟨d,t,f,.inr (across_eq e (.inr ⟨(along_order t).2,q⟩))⟩
  obtain ⟨d,hd,e⟩ := ok.1.isPreconnected.intermediate_value i j
    ((toward_c b).comp continuous_fst).continuousOn
    (show toward b w ∈ Icc (toward b a) (toward b v) from
      ⟨(le_abs_self _).trans p.le,u1.le⟩)
  obtain ⟨t,f,_⟩ := ok.2 d hd
  exact ⟨d,t,f,.inl (across_eq e (.inl ⟨(along_order t).1,q⟩))⟩

theorem near_coverage (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k) (s : SplitSlab γ) :
    ∃ (b : Bool) (d : ℝ), d < 1 ∧
      ∀ w, py w ≠ 0 → d < toward b w → UsedNear γ ρ k b w := by
  have o := open_slab c pos bd s
  obtain ⟨b,m,z,h⟩ := reach c inj cr bd miss wrap kp s o
  exact ⟨b,_,toward_abs b _ (h.mid_off c inj cr bd miss s o),fun _ n a => h.uses n a⟩

def run (b : Bool) (P : ℂ) : ℝ := if b then P.re else 1-P.re

theorem narrow {w : Circle} (s : SplitSlab γ) (o : OpenSlab ρ)
    (h : UsedNear γ ρ k b w) : |(γ w).im| < run b (γ w) := by
  obtain ⟨⟨z,v⟩,d,i,e⟩ := h
  obtain ⟨a,f,g,j⟩ := slab_inequalities o i
  cases b
  · change py z < 0 ∧ 0 < py v at d
    have r := s.upper z d.1.le
    have t := s.lower v d.2.le
    change z = w ∨ v = w at e
    rcases e with rfl|rfl <;> simp only [run,Bool.false_eq_true,if_false,abs_lt] <;>
      constructor <;> linarith
  change 0 < py z ∧ py v < 0 at d
  have r := s.lower z d.1.le
  have t := s.upper v d.2.le
  change z = w ∨ v = w at e
  rcases e with rfl|rfl <;> simp only [run,if_true,abs_lt] <;> constructor <;> linarith

def WideAt (γ : Circle → ℂ) (b : Bool) : Prop :=
  ∀ d : ℝ, d < 1 → ∃ w, py w ≠ 0 ∧ d < toward b w ∧ run b (γ w) ≤ |(γ w).im|

theorem square_of_wide_ends (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ)
    (l : WideAt γ true) (r : WideAt γ false) : Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,d,h,all⟩ := near_coverage c inj cr pos bd miss (wrap miss) one_pos s
  have w : WideAt γ b := by cases b <;> assumption
  obtain ⟨v,n,t,e⟩ := w d h
  exact (not_le.mpr (narrow s (open_slab c pos bd s) (all v n t))) e

end SquarePeg.ArcReturn
