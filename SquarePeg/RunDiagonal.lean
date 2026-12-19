import SquarePeg.RunEarly

/-!
# The exact √2 retreat on a single family of actual diagonal predictions

Two exterior ends in the short strip have different threshold bits.
Their limiting real parameters are allowed to differ. The sign of
the missing prediction is constant under square exclusion.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Real Test

variable {γ : ℝ → ℂ} {a : Sectors γ} {b : ℝ}

theorem pred_cont (h : Continuous γ) : Continuous (pred γ) :=
  (Test.G.continuous h).2.2.1

theorem pred_diag (γ : ℝ → ℂ) (x : ℝ) : pred γ (x,x) = γ x := by
  simp [pred,atPair,Z]

theorem Short.mono {d : ℝ} (s : Short a b) (hd : 0 < d) (db : d ≤ b) : Short a d :=
  ⟨hd,db.trans s.small,fun z hz => s.close z (band_mono db hz)⟩

theorem slide (b : ℝ) (z : Plane) (hz : z ∈ band b) (x : ℝ) (hx : x ∈ Ico z.1 z.2) :
    (x,z.2) ∈ band b :=
  ⟨sub_pos.mpr hx.2,(sub_le_sub_left hx.1 z.2).trans_lt hz.2⟩

theorem scale : 0 < (√2)⁻¹ ∧ (√2)⁻¹ < 1 :=
  ⟨by positivity,inv_lt_one_of_one_lt₀ (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2])⟩

namespace Short
variable (s : Short a b) (h : Calibrated a)
include s h

theorem earlier {z : Plane} (m : z ∈ band b) (e : r a z = 0) (j : charge a z ≠ 0) :
    ∃ t ∈ Ico (z.1-1/2) z.1, pred γ z = γ t := by
  have hz := (a.boundary _).mp (show a.ρ (pred γ z) = 0 from e)
  have ne : γ z.1 ≠ pred γ z :=
    (Test.G.shot (mem_range_self _) (mem_range_self _) (s.apart h z m)).zx.symm
  have u := a.positive _ (mem_range_self z.1) _ hz ne
  have high := (s.selected h m e j).2
  change 3/4 < (-1 : ℝ) * (gap a.k (γ z.1) (γ z.2) - gap a.k (γ z.1) (pred γ z)) at high
  rw [h.forward m.1 (m.2.trans_le (s.small.trans (by norm_num)))] at high
  let w := z.1 + gap a.k (γ z.1) (pred γ z)
  refine ⟨w-1,⟨by unfold w; linarith [m.1], by unfold w; linarith [u.2]⟩,?_⟩
  rw [h.periodic.sub_eq]
  exact (h.seek hz ne).symm

theorem setup :
    ∃ g, Run.Earlier γ a.ρ (pred γ) g (band b) (charge a) (√2)⁻¹ := by
  obtain ⟨g,cg,dg,good⟩ := h.earlier_extension (pred_cont h.cont) (pred_diag _)
  obtain ⟨cn,cp⟩ := s.bits h
  refine ⟨g,h.cont,a.cr,pred_cont h.cont,cg,dg,band_open _,band_convex _,
    fun _ m => sub_pos.mp m.1,slide _,s.apart h,scale,fun _ _ => ratio _ _,
    h.local_chart,Run.charge_cont cn cp,?_⟩
  intro z m e j
  obtain ⟨t,w,f⟩ := s.earlier h m e j
  rw [good z t ⟨w.1,w.2.le⟩ f]
  exact ⟨w.2,f⟩

theorem many {p q : Plane} {x y : ℝ}
    (l : Run.Outside (r a) (band b) p x) (u : Run.Outside (r a) (band b) q y)
    (hp : 1/2 < Test.G.level a p) (hq : Test.G.level a q < 1/2) :
    ∃ g, Run.Many γ a.ρ (pred γ) g (band b) (charge a) (√2)⁻¹ := by
  obtain ⟨g,hg⟩ := s.setup h
  obtain ⟨cn,cp⟩ := s.bits h
  have left : 1 ≤ near (Test.G.level a p) := Int.le_floor.mpr (by push_cast; linarith)
  have right : near (Test.G.level a q) < 1 := Int.floor_lt.mpr (by push_cast; linarith)
  refine ⟨g,Run.Earlier.of_outside (A := minus a) (B := plus a) hg cn cp l u ?_⟩
  simp [minus,threshold,left,not_le.mpr right]

end Short

def Family (a : Sectors γ) (b : ℝ) : Prop :=
  ∃ g : Plane → ℝ, ∃ K : ℕ → Set Plane, Monotone K ∧
    (∀ n, IsCompact (K n) ∧ IsConnected (K n)) ∧ IsConnected (⋃ n, K n) ∧
    (∀ z ∈ ⋃ n, K n, z ∈ band b ∧ g z < z.1 ∧ pred γ z = γ (g z) ∧
      Test.G.inside a z = 0 ∧ 3/4 < Test.G.span a z) ∧
    ((∀ z ∈ ⋃ n, K n, a.ρ (atPair γ Test.G.W z) < 0) ∨
      (∀ z ∈ ⋃ n, K n, 0 < a.ρ (atPair γ Test.G.W z))) ∧
    ∃ e > 0, ∀ d : ℝ, 0 < d → d < e → ∃ z ∈ ⋃ n, K n, Run.Retreat γ g (√2)⁻¹ d z

theorem Short.family (s : Short a b) (h : Calibrated a)
    (miss : ¬ Exchange.HasCenteredSquare (range γ)) {p q : Plane} {x y : ℝ}
    (l : Run.Outside (r a) (band b) p x) (u : Run.Outside (r a) (band b) q y)
    (hp : 1/2 < Test.G.level a p) (hq : Test.G.level a q < 1/2) : Family a b := by
  obtain ⟨g,K,m,c,conn,actual,scale⟩ := s.many h l u hp hq
  refine ⟨g,K,m,c,conn,?_,?_,scale⟩
  · intro z hz
    obtain ⟨t,e,j,w,f⟩ := actual z hz
    exact ⟨t,w,f,s.selected h t e j⟩
  apply fixed_sign conn (a.cr.comp (Test.G.continuous h.cont).2.2.2).continuousOn
  intro z hz e
  obtain ⟨t,_,_,_,f⟩ := actual z hz
  exact miss (Test.G.square (mem_range_self _) (mem_range_self _) (s.apart h z t)
    ⟨g z,f.symm⟩ ((a.boundary _).mp e))

end SquarePeg.SidePasting.Diagonal
