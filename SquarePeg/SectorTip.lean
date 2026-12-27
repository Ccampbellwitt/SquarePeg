import SquarePeg.SweepWalls
import SquarePeg.ProjectedAngles

/-!
# A shifted chord condition at a tip of two graphs

Use coordinates centered at the tip. The first vertex is on the
upper arm and the last on the lower arm. The first edge goes west
and the second goes down, even if a third vertex is on the same
arm as the first one. Along a sweep this forces a member whose
horizontal shift equals the height lost on the long edge.
-/

noncomputable section
namespace SquarePeg.SectorTip
open Set Real Exchange ChartBundle InvariantFour TurnLabels MeanCorner
  LongSweep LocalizedSweep PatchCompact SweepWalls ProjectedAngles

variable {γ : ℝ → ℂ} {D : ChartData γ} {t r s a b d c : ℝ} {w : ℂ} {q : Four}

def X (γ : ℝ → ℂ) (t : ℝ) (w : ℂ) (s : ℝ) := (w * γ s).re - (w * γ t).re
def Y (γ : ℝ → ℂ) (t : ℝ) (w : ℂ) (s : ℝ) := (w * γ s).im - (w * γ t).im

structure Graphs (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) : Prop where
  pos : 0 < r
  left : StrictAntiOn (X γ t w) (Icc (t-r) t)
  right : StrictMonoOn (X γ t w) (Icc t (t+r))
  above : ∀ s ∈ Ico (t-r) t, 0 < Y γ t w s
  below : ∀ s ∈ Ioc t (t+r), Y γ t w s < 0

theorem Graphs.shrink (g : Graphs γ t r w) (hs : 0 < s) (sr : s ≤ r) :
    Graphs γ t s w :=
  ⟨hs,g.left.mono (Icc_subset_Icc (sub_le_sub_left sr _) le_rfl),
    g.right.mono (Icc_subset_Icc le_rfl (add_le_add_left sr _)),
    fun x hx => g.above x ⟨(sub_le_sub_left sr _).trans hx.1,hx.2⟩,
    fun x hx => g.below x ⟨hx.1,hx.2.trans (add_le_add_left sr _)⟩⟩

theorem Graphs.ne (g : Graphs γ t r w) : w ≠ 0 := by
  intro e
  have h := g.above (t-r) ⟨le_rfl,sub_lt_self _ g.pos⟩
  simp [Y,e] at h

theorem Graphs.across (g : Graphs γ t r w) : Across γ t r := by
  apply across_of_projections (u := -w) (v := w)
  · intro a ha b hb e
    simpa only [X,sub_lt_sub_iff_right,neg_mul,Complex.neg_re,neg_lt_neg_iff]
      using g.left ha hb e
  · intro a ha b hb e
    simpa only [X,sub_lt_sub_iff_right] using g.right ha hb e

theorem Graphs.x_left (g : Graphs γ t r w) (ha : a ∈ Ico (t-r) t) :
    0 < X γ t w a := by
  have h := g.left (Ico_subset_Icc_self ha) ⟨(sub_lt_self _ g.pos).le,le_rfl⟩ ha.2
  simpa [X] using h

theorem Graphs.x_right (g : Graphs γ t r w) (hc : c ∈ Ioc t (t+r)) :
    0 < X γ t w c := by
  have h := g.right ⟨le_rfl,(lt_add_of_pos_right _ g.pos).le⟩
    (Ioc_subset_Icc_self hc) hc.1
  simpa [X] using h

/-- Express all four projections using coordinates on the actual curve. -/
structure Placed (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) (q : Four) (a b d c : ℝ) : Prop where
  first : a ∈ Ico (t-r) t
  last : c ∈ Ioc t (t+r)
  ab : a < b
  bd : b < d
  dc : d < c
  eq : q = ((γ a,γ b),(γ d,γ c))
  west₁ : west w q = X γ t w a - X γ t w b
  west₂ : west w q = X γ t w c - X γ t w d
  fall₁ : fall w q = Y γ t w a - Y γ t w b
  fall₂ : fall w q = Y γ t w c - Y γ t w d
  shift₁ : shift w q = X γ t w c - X γ t w a
  shift₂ : shift w q = X γ t w d - X γ t w b
  drop₁ : drop w q = Y γ t w a - Y γ t w c

theorem placed (g : Graphs γ t r w) (loc : ClosedPatch γ t r q) (hm : Midpoint q) :
    ∃ a b d c, Placed γ t r w q a b d c := by
  obtain ⟨a,b,d,c,ha,hc,ab,bd,dc,_,rfl⟩ := loc
  have e : γ b + γ c = γ a + γ d := by
    simp only [Midpoint] at hm
    linear_combination hm
  obtain ⟨l,k⟩ := g.across a b d c ha hc ab bd dc e
  have ex := congrArg (fun z => (w * z).re) e
  have ey := congrArg (fun z => (w * z).im) e
  refine ⟨a,b,d,c,⟨ha,l⟩,⟨k,hc⟩,ab,bd,dc,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [west,fall,shift,drop,side,rot,X,Y,mul_add,mul_sub,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] at ex ey ⊢
    linarith only [ex,ey]

theorem Placed.positive (h : Placed γ t r w q a b d c) (g : Graphs γ t r w) :
    0 < west w q ∧ 0 < drop w q := by
  refine ⟨?_,h.drop₁.symm ▸ sub_pos.mpr ((g.below _ h.last).trans (g.above _ h.first))⟩
  rcases le_or_gt b t with hb|hb
  · rw [h.west₁]
    exact sub_pos.mpr (g.left (Ico_subset_Icc_self h.first)
      ⟨h.first.1.trans h.ab.le,hb⟩ h.ab)
  · rw [h.west₂]
    exact sub_pos.mpr (g.right ⟨(hb.trans h.bd).le,h.dc.le.trans h.last.2⟩
      (Ioc_subset_Icc_self h.last) h.dc)

theorem shifted_lt (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (ha : Allowed D q) (hp : 0 < west w q) (e : shift w q = fall w q) :
    drop w q < west w q := by
  have hw : w ≠ 0 := fun h => by simp [west,h] at hp
  have wp := Complex.normSq_pos.mpr hw
  have le : ‖w * side (rot q)‖ ^ 2 ≤ ‖w * side q‖ ^ 2 := by
    rw [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left ha.2.2.2 (norm_nonneg _)
  have R (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  have ss : shift w q ^ 2 + drop w q ^ 2 ≤ west w q ^ 2 + fall w q ^ 2 := by
    simpa only [R,shift,drop,west,fall,neg_sq] using le
  have hh : drop w q ≤ west w q := by
    apply le_of_sq_le_sq _ hp.le
    rw [e] at ss
    linarith only [ss]
  refine hh.lt_of_ne (fun eq => hn ?_)
  have len : ‖w * side (rot q)‖ ^ 2 = ‖w * side q‖ ^ 2 := by
    have h : shift w q ^ 2 + drop w q ^ 2 = west w q ^ 2 + fall w q ^ 2 :=
      by rw [eq,e,add_comm]
    simpa only [R,shift,drop,west,fall,neg_sq] using h
  have ll : ‖side (rot q)‖ = ‖side q‖ := by
    rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_mul,norm_mul] at len
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hw) len
  have hd : dot q = 0 := by
    rw [← prodDiff_eq_dot ha.2.1,LongSweep.diff ha.2.1,ll,sub_self]
  have dot0 : sideDot q = 0 := by
    have e₁ := projected_dot w q
    rw [e,eq,mul_comm,sub_self] at e₁
    exact (mul_eq_zero.mp e₁.symm).resolve_left wp.ne'
  have hi : imbalance q = 0 := by rw [imbalance_eq_sideDot ha.2.1,dot0,mul_zero]
  refine square_of_joint_zero ?_ hd hi
  obtain ⟨⟨a,b,d,c,ab,bd,dc,ca,rfl⟩,hm,_⟩ := ha
  refine ⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,?_,
    D.inj a c (by linarith) ca,D.inj b d bd (by linarith)⟩
  simp only [Midpoint] at hm
  dsimp only
  linear_combination hm

/-- The residual shift changes sign between the two equal-side exits. -/
theorem shifted (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (g : Graphs γ t r w) {S : Set Four} (sw : Sweep D t r S) :
    ∃ q ∈ S, shift w q = fall w q ∧ drop w q < west w q := by
  obtain ⟨_,ks,ok,shape⟩ := sw
  have pos (p) (hp : p ∈ S) : 0 < west w p ∧ 0 < drop w p := by
    obtain ⟨_,_,_,_,h⟩ := placed g (ok p hp).1 (ok p hp).2.2.1
    exact h.positive g
  obtain ⟨lo,hi⟩ := ProjectedAngles.signs D hn ks (fun _ hp => (ok _ hp).2)
    (fun _ hp => (pos _ hp).1) (fun _ hp => (pos _ hp).2)
    (shape (fun _ => PrincipalSweep.mid) continuous_const)
  obtain ⟨p,hp,ep⟩ := shape (fun _ => 0) continuous_const
  obtain ⟨z,hz,ez⟩ := shape (fun _ => 1) continuous_const
  let f := fun q => shift w q - fall w q
  have cf : Continuous f := by unfold f shift fall side rot; fun_prop
  obtain ⟨q,hq,e⟩ := ks.isPreconnected.intermediate_value hp hz cf.continuousOn
    (show (0:ℝ) ∈ Icc (f p) (f z) from
      ⟨(sub_neg.mpr (lo p hp ep)).le,(sub_pos.mpr (hi z hz ez)).le⟩)
  exact ⟨q,hq,sub_eq_zero.mp e,shifted_lt D hn (ok _ hq).2 (pos q hq).1 (sub_eq_zero.mp e)⟩

def Match (γ : ℝ → ℂ) (t r : ℝ) (w : ℂ) (a c : ℝ) : Prop :=
  ∃ b d q, Placed γ t r w q a b d c ∧
    shift w q = fall w q ∧ drop w q < west w q

private theorem on_arc (D : ChartData γ) (hr : r < 1/4)
    (ha : a ∈ Icc (t-r) (t+r)) (hb : b ∈ Icc (t-r) (t+r)) (e : γ a = γ b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (D.inj a b h (by linarith [ha.1,hb.2]) e).elim
  · exact h
  · exact (D.inj b a h (by linarith [hb.1,ha.2]) e.symm).elim

/-- Both outer vertices can be prescribed separately. We impose
the shift equation after fixing the requested outer vertex. -/
theorem prescriptions (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (st : Site D t) (g : Graphs γ t r w) (hr : r < 1/4) :
    ∃ η > (0:ℝ), η ≤ r ∧
      (∀ a ∈ Ioo (t-η) t, ∃ c, Match γ t r w a c) ∧
      (∀ c ∈ Ioo t (t+η), ∃ a, Match γ t r w a c) := by
  obtain ⟨_,_,δ,hδ,wall⟩ := walls st g.pos hr g.across
  let η := min δ r
  have he : 0 < η := lt_min hδ g.pos
  have ed : η ≤ δ := min_le_left _ _
  have er : η ≤ r := min_le_right _ _
  refine ⟨η,he,er,?_,?_⟩
  · intro a ha
    obtain ⟨v,hv⟩ := exists_between (lt_add_of_pos_right t hδ)
    obtain ⟨_,hw⟩ := wall a ⟨(sub_le_sub_left ed _).trans_lt ha.1,ha.2⟩ v hv
    obtain ⟨S,sw,first⟩ := (fixed_vertices hr g.across hw).1
    obtain ⟨p,hp,eq,lt⟩ := shifted D hn g sw
    obtain ⟨a',b,d,c,h⟩ := placed g (sw.2.2.1 p hp).1 (sw.2.2.1 p hp).2.2.1
    have ea : γ a' = γ a := (congrArg (fun q : Four => q.1.1) h.eq).symm.trans (first p hp)
    have e : a' = a := on_arc D hr
      ⟨h.first.1,by linarith [h.first.2]⟩ ⟨by linarith [ha.1],by linarith [ha.2]⟩ ea
    subst a'
    exact ⟨c,b,d,p,h,eq,lt⟩
  · intro c hc
    obtain ⟨u,hu⟩ := exists_between (sub_lt_self t hδ)
    obtain ⟨_,hw⟩ := wall u hu c ⟨hc.1,hc.2.trans_le (add_le_add_left ed _)⟩
    obtain ⟨S,sw,last⟩ := (fixed_vertices hr g.across hw).2
    obtain ⟨p,hp,eq,lt⟩ := shifted D hn g sw
    obtain ⟨a,b,d,c',h⟩ := placed g (sw.2.2.1 p hp).1 (sw.2.2.1 p hp).2.2.1
    have ec : γ c' = γ c := (congrArg (fun q : Four => q.2.2) h.eq).symm.trans (last p hp)
    have e : c' = c := on_arc D hr ⟨by linarith [h.last.1],h.last.2⟩
      ⟨by linarith [hc.1],by linarith [hc.2]⟩ ec
    subst c'
    exact ⟨a,b,d,p,h,eq,lt⟩

theorem Graphs.x_nonneg (g : Graphs γ t r w) (ha : a ∈ Icc (t-r) (t+r)) :
    0 ≤ X γ t w a := by
  rcases lt_trichotomy a t with h|h|h
  · exact (g.x_left ⟨ha.1,h⟩).le
  · simp [X,h]
  · exact (g.x_right ⟨h,ha.2⟩).le

theorem Match.cone (h : Match γ t r w a c) (g : Graphs γ t r w) :
    Y γ t w a < X γ t w a ∧ -Y γ t w c < X γ t w c := by
  obtain ⟨b,d,q,p,_,h⟩ := h
  have x := g.x_nonneg (show b ∈ Icc (t-r) (t+r) from
    ⟨p.first.1.trans p.ab.le,(p.bd.trans p.dc).le.trans p.last.2⟩)
  have z := g.x_nonneg (show d ∈ Icc (t-r) (t+r) from
    ⟨p.first.1.trans (p.ab.trans p.bd).le,p.dc.le.trans p.last.2⟩)
  constructor
  · linarith only [h,p.west₁,p.drop₁,x,g.below _ p.last]
  · linarith only [h,p.west₂,p.drop₁,z,g.above _ p.first]

end SquarePeg.SectorTip
end
