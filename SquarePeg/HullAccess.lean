import SquarePeg.HullEnds

/-!
# One supporting direction kills both access limits

Use a lift z of a support away from both tips. When z falls on
the wrong side of H, compare again at the earlier representative
of the very same point in (H,H+1). The two integer comparisons
would force zero sum. No signed subdegree of a family of contacts
is needed.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {γ : ℝ → ℂ}
  {k : Chart γ} {b c d : T → ℝ} {p : T → ℂ}
  {x y r : ℤ} {A H : ℝ} {f g : ℕ → T}

theorem earlier_period (per : Function.Periodic γ 1)
    (inj : ∀ u v, v-u < 1 → InjOn γ (Icc u v))
    {z : ℝ} (sz : Supports γ z) (ne : γ z ≠ γ H) (hz : H < z) :
    ∃ w ∈ Ioo H (H+1), Supports γ w ∧ w ≤ z := by
  obtain ⟨w,hw,e⟩ := per.exists_mem_Ico zero_lt_one z H
  have lo : H < w := hw.1.lt_of_ne (fun h => ne (by rw [h,e]))
  have le : w ≤ z := by
    by_contra! a
    exact a.ne (inj z w (by linarith [hw.2]) (left_mem_Icc.mpr a.le) (right_mem_Icc.mpr a.le) e)
  obtain ⟨n,hn,s⟩ := sz
  exact ⟨w,⟨lo,hw.2⟩,⟨n,hn,fun t => by rw [← e]; exact s t⟩,le⟩

namespace Frame
variable (a : Frame k b c d p) (turn : ∀ t, Turns γ (b t) (c t) (p t))
  (fx : ∀ t, k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
  (gy : ∀ t, k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)
  (e : LongDB k b c d p f A r) (v : LongCD k b c d p g H r)

include a turn fx gy e v in
theorem at_support (sum : x+y ≠ 0) {z : ℝ} (hz : z ∈ Ioo (A-1) A)
    (sz : Supports γ z) (ne : γ z ≠ γ H) : z < H ∧ r = 0 := by
  let s := a.sweep turn fx gy
  have l := a.first_limit turn fx gy e hz
  have close : |-(r:ℝ)-((-r:ℤ):ℝ)| < 1/2 := by simp
  have u := (a.fixed turn fx gy sz).1
  rcases lt_or_gt_of_ne (show z ≠ H from fun h => ne (congrArg γ h)) with h|h
  · have m : Tendsto (s.F.read z ∘ g) atTop (𝓝 (-1/8:ℝ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [(v.atD.sub_const 1).eventually
        (lt_mem_nhds (show z < H+1-1 by linarith))] with j t
      exact ((s.F.read_left (t := g j) (z := z) (le_of_lt t)).trans
        (a.fl turn fx gy _)).symm
    have same := u.same (s.F.continuous_read z) l m close
      (show |(-1/8:ℝ)-((0:ℤ):ℝ)| < 1/2 by
        rw [Int.cast_zero,sub_zero,abs_of_neg (by norm_num : (-1/8:ℝ)<0)]; norm_num)
    exact ⟨h,by omega⟩
  have m : Tendsto (s.F.read z ∘ g) atTop (𝓝 ((x:ℝ)-1/8)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [v.atB.eventually (gt_mem_nhds h)] with j t
    exact ((s.F.read_right (t := g j) (z := z) (le_of_lt t)).trans
      (a.fr turn fx gy _)).symm
  have one := u.same (s.F.continuous_read z) l m close
    (show |(x:ℝ)-1/8-x| < 1/2 by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨w,hw,sw,le⟩ := earlier_period a.per a.inj sz ne h
  have ll := a.second_limit turn fx gy v hw
  have mm : Tendsto (s.G.read w ∘ f) atTop (𝓝 (1/8-(y:ℝ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [e.atC.eventually (lt_mem_nhds (le.trans_lt hz.2))] with j t
    exact ((s.G.read_left (t := f j) (z := w) (le_of_lt t)).trans
      (a.gl turn fx gy _)).symm
  have two := (a.fixed turn fx gy sw).2.same (s.G.continuous_read w) ll mm close
    (show |1/8-(y:ℝ)-((-y:ℤ):ℝ)| < 1/2 by
      rw [Int.cast_neg,abs_lt]; constructor <;> linarith)
  omega


include a turn fx gy e v in
theorem no_between (sum : x+y ≠ 0) {w : ℝ} (sw : Supports γ w)
    (lo : A < w) (hi : w < H) : False := by
  let s := a.sweep turn fx gy
  obtain ⟨u,t⟩ := a.fixed turn fx gy sw
  have p₁ : Tendsto (s.F.read w ∘ f) atTop (𝓝 ((x:ℝ)-1/8)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [e.atB.eventually (gt_mem_nhds lo)] with j hj
    exact ((s.F.read_right (t := f j) (z := w) (le_of_lt hj)).trans
      (a.fr turn fx gy _)).symm
  have p₂ : Tendsto (s.F.read w ∘ g) atTop (𝓝 (-1/8:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(v.atD.sub_const 1).eventually
      (lt_mem_nhds (show w < H+1-1 by linarith))] with j hj
    exact ((s.F.read_left (t := g j) (z := w) (le_of_lt hj)).trans
      (a.fl turn fx gy _)).symm
  have q₁ : Tendsto (s.G.read w ∘ f) atTop (𝓝 (1/8:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [e.atD.eventually (gt_mem_nhds lo)] with j hj
    exact ((s.G.read_right (t := f j) (z := w) (le_of_lt hj)).trans
      (a.gr turn fx gy _)).symm
  have q₂ : Tendsto (s.G.read w ∘ g) atTop (𝓝 (1/8-(y:ℝ))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [v.atC.eventually (lt_mem_nhds hi)] with j hj
    exact ((s.G.read_left (t := g j) (z := w) (le_of_lt hj)).trans
      (a.gl turn fx gy _)).symm
  have ex := u.same (s.F.continuous_read w) p₁ p₂
    (show |(x:ℝ)-1/8-x| < 1/2 by rw [abs_lt]; constructor <;> linarith)
    (show |(-1/8:ℝ)-((0:ℤ):ℝ)| < 1/2 by rw [Int.cast_zero,abs_lt]; constructor <;> norm_num)
  have ey := t.same (s.G.continuous_read w) q₁ q₂
    (show |(1/8:ℝ)-((0:ℤ):ℝ)| < 1/2 by rw [Int.cast_zero,abs_lt]; constructor <;> norm_num)
    (show |1/8-(y:ℝ)-((-y:ℤ):ℝ)| < 1/2 by
      rw [Int.cast_neg,abs_lt]; constructor <;> linarith)
  omega

include a turn fx gy e v in
/-- The two collapse lifts straddle each supporting reading away
from the limiting tips. The vertex D realizes the latter lift. -/
theorem support_D (sum : x+y ≠ 0) {z : ℝ} (hz : z ∈ Ioo (A-1) A)
    (sz : Supports γ z) (ne : γ z ≠ γ H) :
    H ∈ Ioo z (z+1) ∧ ∃ t, d t = z+1 := by
  have zh := (a.at_support turn fx gy e v sum hz sz ne).1
  have za : A < z+1 := by linarith [hz.1]
  have sz' : Supports γ (z+1) := by
    unfold Supports
    rw [a.per z]
    exact sz
  have hz' : H < z+1 := by
    rcases lt_trichotomy H (z+1) with lt|eq|gt
    · exact lt
    · exact False.elim (ne (by rw [eq,a.per z]))
    exact False.elim (a.no_between turn fx gy e v sum sz' za gt)
  obtain ⟨i,hi⟩ := (e.atD.eventually (gt_mem_nhds za)).exists
  obtain ⟨j,hj⟩ := (v.atD.eventually
    (lt_mem_nhds (show z+1 < H+1 by linarith))).exists
  obtain ⟨t,_,et⟩ := isPreconnected_univ.intermediate_value (mem_univ (f i))
    (mem_univ (g j)) a.cd.continuousOn
    (show z+1 ∈ Icc (d (f i)) (d (g j)) from ⟨le_of_lt hi,le_of_lt hj⟩)
  exact ⟨⟨zh,hz'⟩,t,et⟩

include a turn fx gy e v in
/-- With nonzero sum the common access must vanish, the absolute
tip span is below a period, and at least one arc label is zero. -/
theorem access_zero (sum : x+y ≠ 0) : r = 0 ∧ |H-A| < 1 ∧ (x = 0 ∨ y = 0) := by
  have hp := (turn (f 0)).behind a.cg (a.ord _).1.le
  obtain ⟨z,hz,sz,ne⟩ := supporting a.cg a.per (hp.mono (subset_univ _)) A H
  have hr := (a.at_support turn fx gy e v sum hz sz ne).2
  have span := (a.support_D turn fx gy e v sum hz sz ne).1
  refine ⟨hr,abs_lt.mpr ⟨by linarith [hz.1,span.1],by linarith [hz.2,span.2]⟩,?_⟩
  apply a.one_zero turn fx gy e.atB e.atC e.atD
  simpa only [hr,Int.cast_zero] using e.access

end Frame
end SquarePeg.Hull
