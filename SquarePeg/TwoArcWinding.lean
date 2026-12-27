import SquarePeg.WindingClassification
import SquarePeg.TentacleWinding

/-!
# Winding of two embedded arcs with common endpoints

Both arcs are parametrized in the same direction. Traversing the second
backwards produces an embedded loop. A single orientation works at every
point off the loop, giving the sharp bound on winding *differences*.
-/

noncomputable section
namespace SquarePeg.TwoArcWinding
open Set Real Mirror PolygonChart WindingClassification
open scoped unitInterval

/-- Two embedded arcs agreeing only at their common endpoints. -/
structure Simple (f g : I → ℂ) : Prop where
  cf : Continuous f
  cg : Continuous g
  injf : Function.Injective f
  injg : Function.Injective g
  start : f 0 = g 0
  finish : f 1 = g 1
  meet : ∀ s t, f s = g t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)

/-- Winding in turns, defined by the difference of the two increments. -/
def index (f g : I → ℂ) (Z : ℂ) : ℝ :=
  (change (fun s => f s - Z) - change (fun s => g s - Z)) / (2 * π)

variable {f g : I → ℂ} {Z Y : ℂ}

private def raw (f g : I → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1/2 then IccExtend zero_le_one f (2*t)
  else IccExtend zero_le_one g (2 - 2*t)

private lemma raw_f (f g : I → ℂ) (s : I) : raw f g (s.val/2) = f s := by
  rw [raw, if_pos (by linarith [s.2.2]), show 2 * (s.val/2) = s.val by ring,
    IccExtend_val]

private lemma raw_g (h : Simple f g) (t : I) : raw f g (1 - t.val/2) = g t := by
  by_cases ht : t = 1
  · subst t
    rw [show 1 - (1 : I).val/2 = (1 : I).val/2 by norm_num, raw_f, h.finish]
  · have ht' : t.val < 1 := lt_of_le_of_ne t.2.2 (fun he => ht (Subtype.ext he))
    rw [raw, if_neg (by linarith), show 2 - 2 * (1 - t.val/2) = t.val by ring,
      IccExtend_val]

private lemma rep {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    (∃ s : I, x = s.val/2) ∨ (∃ t : I, x = 1 - t.val/2) := by
  by_cases h : x ≤ 1/2
  · exact Or.inl ⟨⟨2*x, by constructor <;> linarith [hx.1]⟩, by dsimp; ring⟩
  · exact Or.inr ⟨⟨2-2*x, by constructor <;> linarith [hx.2]⟩, by dsimp; ring⟩

private lemma raw_inj (h : Simple f g) : InjOn (raw f g) (Ico (0:ℝ) 1) := by
  intro x hx y hy e
  rcases rep hx with ⟨s,rfl⟩ | ⟨s,rfl⟩ <;> rcases rep hy with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · rw [raw_f, raw_f] at e
    rw [h.injf e]
  · rw [raw_f, raw_g h] at e
    rcases h.meet _ _ e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · norm_num at hy
    · norm_num
  · rw [raw_g h, raw_f] at e
    rcases h.meet _ _ e.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · norm_num at hx
    · norm_num
  · rw [raw_g h, raw_g h] at e
    rw [h.injg e]

private def loop (f g : I → ℂ) (t : ℝ) : ℂ :=
  AddCircle.liftIco (1 : ℝ) 0 (raw f g)
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) t)

private lemma loop_per (f g : I → ℂ) : Function.Periodic (loop f g) 1 := by
  intro t
  have h1 : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
      (1 : ℝ) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (by simp)
  unfold loop
  rw [map_add, h1, add_zero]

private lemma ends (h : Simple f g) : raw f g 0 = raw f g 1 := by
  simpa using (raw_f f g 0).trans (h.start.trans (raw_g h 0).symm)

private lemma loop_cont (h : Simple f g) : Continuous (loop f g) := by
  have c : Continuous (raw f g) := by
    unfold raw
    have ca : Continuous (IccExtend zero_le_one f) := h.cf.Icc_extend'
    have cb : Continuous (IccExtend zero_le_one g) := h.cg.Icc_extend'
    apply Continuous.if_le (ca.comp (continuous_const.mul continuous_id))
      (cb.comp (continuous_const.sub (continuous_const.mul continuous_id)))
      continuous_id continuous_const
    intro x hx
    change x = 1/2 at hx
    subst x
    norm_num [Function.comp_apply]
    exact h.finish
  show Continuous ((AddCircle.liftIco (1 : ℝ) 0 (raw f g)) ∘
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
  exact (AddCircle.liftIco_zero_continuous (ends h) c.continuousOn).comp
    (AddCircle.continuous_mk' (1 : ℝ))

private lemma loop_raw (h : Simple f g) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    loop f g x = raw f g x := by
  have e (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : loop f g t = raw f g t :=
    AddCircle.liftIco_zero_coe_apply ht
  rcases hx.2.eq_or_lt with rfl | ht
  · have p : loop f g 1 = loop f g 0 := by simpa using loop_per f g 0
    exact p.trans ((e _ (by norm_num)).trans (ends h))
  · exact e x ⟨hx.1,ht⟩

private lemma loop_fract (h : Simple f g) (t : ℝ) :
    loop f g t = raw f g (Int.fract t) := by
  have e : loop f g (Int.fract t) = loop f g t := by
    simpa only [Int.fract, mul_one] using (loop_per f g).sub_int_mul_eq (x := t) ⌊t⌋
  exact e.symm.trans (loop_raw h ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)

private lemma loop_inj (h : Simple f g) :
    ∀ u v : ℝ, u < v → v < u + 1 → loop f g u ≠ loop f g v := by
  intro u v h₁ h₂ he
  rw [loop_fract h u, loop_fract h v] at he
  have e := raw_inj h ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩
    ⟨Int.fract_nonneg v, Int.fract_lt_one v⟩ he
  unfold Int.fract at e
  have hl : ⌊u⌋ < ⌊v⌋ := by
    exact_mod_cast (show (⌊u⌋ : ℝ) < ⌊v⌋ by linarith)
  have hu : ⌊v⌋ < ⌊u⌋ + 1 := by
    exact_mod_cast (show (⌊v⌋ : ℝ) < ⌊u⌋ + 1 by linarith)
  omega

private lemma loop_off (h : Simple f g) (hz : Z ∉ range f ∪ range g) :
    Z ∉ range (loop f g) := by
  rintro ⟨x,rfl⟩
  apply hz
  rw [loop_fract h]
  rcases rep ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩ with ⟨s,hs⟩ | ⟨s,hs⟩
  · exact Or.inl ⟨s, by rw [hs, raw_f]⟩
  · exact Or.inr ⟨s, by rw [hs, raw_g h]⟩

private def first (s : I) : I := ⟨s.val/2, by constructor <;> linarith [s.2.1,s.2.2]⟩
private def second (s : I) : I := ⟨1-s.val/2, by constructor <;> linarith [s.2.1,s.2.2]⟩

private lemma loop_index (h : Simple f g) (hz : Z ∉ range f ∪ range g) :
    winding (loop f g) Z = index f g Z := by
  have c : Clear (fun t : I => loop f g t - Z) :=
    ⟨((loop_cont h).comp continuous_subtype_val).sub continuous_const,
      fun t => sub_ne_zero.mpr (fun e => loop_off h hz ⟨t,e⟩)⟩
  obtain ⟨l, r⟩ := c.lift
  have rf : Reads (fun t => f t - Z) (l ∘ first) := by
    refine ⟨r.1.comp (by unfold first; fun_prop), fun t => ?_⟩
    rw [Function.comp_apply, r.2]
    dsimp only
    rw [loop_raw h (first t).2]
    change AlignedIncidence.bearing (raw f g (t.val/2) - Z) = _
    rw [raw_f]
  have rg : Reads (fun t => g t - Z) (l ∘ second) := by
    refine ⟨r.1.comp (by unfold second; fun_prop), fun t => ?_⟩
    rw [Function.comp_apply, r.2]
    dsimp only
    rw [loop_raw h (second t).2]
    change AlignedIncidence.bearing (raw f g (1 - t.val/2) - Z) = _
    rw [raw_g h]
  have h0 : first 0 = 0 := Subtype.ext (by norm_num [first])
  have h1 : second 0 = 1 := Subtype.ext (by norm_num [second])
  have hj : first 1 = second 1 := Subtype.ext (by norm_num [first, second])
  unfold winding index
  rw [r.eval,rf.eval,rg.eval]
  simp only [Function.comp_apply,h0,h1,hj]
  ring

/-- One common orientation controls all winding values. -/
theorem Simple.orientation (h : Simple f g) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ Z ∉ range f ∪ range g, index f g Z = 0 ∨ index f g Z = ε := by
  obtain ⟨O,_,he,ho⟩ := exists_orientation (loop_cont h) (loop_per f g) (loop_inj h)
  refine ⟨winding (loop f g) O, he, fun Z hZ => ?_⟩
  rw [← loop_index h hZ]
  exact ho Z (loop_off h hZ)

theorem Simple.mem (h : Simple f g) (hz : Z ∉ range f ∪ range g) :
    index f g Z ∈ ({-1,0,1} : Set ℝ) := by
  obtain ⟨ε,he,ho⟩ := h.orientation
  rcases ho Z hz with e|e <;> rcases he with rfl|rfl <;> norm_num [e]

theorem Simple.sub_mem (h : Simple f g) (hz : Z ∉ range f ∪ range g)
    (hy : Y ∉ range f ∪ range g) :
    index f g Z - index f g Y ∈ ({-1,0,1} : Set ℝ) := by
  obtain ⟨ε,he,ho⟩ := h.orientation
  rcases ho Z hz with e|e <;> rcases ho Y hy with d|d <;>
    rcases he with rfl|rfl <;> norm_num [e,d]

theorem Simple.abs_sub_le_one (h : Simple f g) (hz : Z ∉ range f ∪ range g)
    (hy : Y ∉ range f ∪ range g) : |index f g Z - index f g Y| ≤ 1 := by
  have hh := h.sub_mem hz hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  rcases hh with e|e|e <;> rw [e] <;> norm_num

/-- Linear reparametrization of a curve over an interval. -/
def arc (F : ℝ → ℂ) (a b : ℝ) (s : I) : ℂ := F (a + s.val * (b - a))

theorem param_mem {a b : ℝ} (hab : a ≤ b) (s : I) :
    a + s.val * (b - a) ∈ Icc a b := by
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.mpr hab))
  · linarith [mul_le_mul_of_nonneg_right s.2.2 (sub_nonneg.mpr hab)]

/-- A convenient constructor from two parameter intervals. -/
theorem simple_arcs {F G : ℝ → ℂ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (cf : Continuous F) (cg : Continuous G)
    (if' : InjOn F (Icc a b)) (ig : InjOn G (Icc c d))
    (hs : F a = G c) (he : F b = G d)
    (hm : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x = G y →
      (x = a ∧ y = c) ∨ (x = b ∧ y = d)) :
    Simple (arc F a b) (arc G c d) := by
  have lin {u v : ℝ} (h : u < v) (x y : I)
      (e : u + x.val * (v-u) = u + y.val * (v-u)) : x = y :=
    Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr h.ne') (add_left_cancel e))
  have src {u v : ℝ} (h : u < v) (x : I)
      (e : u + x.val * (v-u) = u) : x = 0 := lin h x 0 (by simpa using e)
  have dst {u v : ℝ} (h : u < v) (x : I)
      (e : u + x.val * (v-u) = v) : x = 1 := lin h x 1 (by
    rw [e, show (1 : I).val = 1 from rfl]; ring)
  refine ⟨cf.comp (continuous_const.add (continuous_subtype_val.mul continuous_const)),
    cg.comp (continuous_const.add (continuous_subtype_val.mul continuous_const)),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y e => lin hab x y
      (if' (param_mem hab.le x) (param_mem hab.le y) e)
  · exact fun x y e => lin hcd x y
      (ig (param_mem hcd.le x) (param_mem hcd.le y) e)
  · simpa [arc] using hs
  · simp only [arc, show (1 : I).val = 1 from rfl, one_mul,
      show a + (b-a) = b by ring, show c + (d-c) = d by ring, he]
  · intro x y e
    rcases hm _ (param_mem hab.le x) _ (param_mem hcd.le y) e with ⟨h,k⟩|⟨h,k⟩
    · exact Or.inl ⟨src hab x h, src hcd y k⟩
    · exact Or.inr ⟨dst hab x h, dst hcd y k⟩

section Wings
open SidePasting Transport Encounter WingWinding SheetSeparation TentacleWinding

variable {A : Reading} {k : Sectors A.γ} {b s d : ℝ} {T : Set Triple}

theorem simple_right (u : UnitPair A k b s d T) (n : NoExtra A b s) :
    Simple (arc A.γ b A.r) (arc (fun t => -Complex.I * A.γ t) A.c s) := by
  apply simple_arcs u.br u.cs A.cg (continuous_const.mul A.cg) (injOn_left_wing u)
  · intro x hx y hy h
    exact injOn_right_wing u hx hy (mul_left_cancel₀ (by simp : -Complex.I ≠ 0) h)
  · simp [A.data.atC, u.one]
  · simp [A.data.atR, u.last_mark, ← mul_assoc]
  · exact fun _ hx _ hy => wing_loop_meet u n hx hy

theorem simple_left (u : UnitPair A k b s d T) (n : NoExtra A b s) :
    Simple (arc A.γ A.c s) (arc (fun t => Complex.I * A.γ t) b A.r) := by
  apply simple_arcs u.cs u.br A.cg (continuous_const.mul A.cg) (injOn_right_wing u)
  · intro x hx y hy h
    exact injOn_left_wing u hx hy (mul_left_cancel₀ Complex.I_ne_zero h)
  · simp [A.data.atC, u.one]
  · simp [A.data.atR, u.last_mark]
  · intro x hx y hy he
    rcases wing_loop_meet' u n hy hx he with h|h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

private lemma right_off (u : UnitPair A k b s d T) (hz : Z ∉ wingLoopRight A b s) :
    Z ∉ range (arc A.γ b A.r) ∪ range (arc (fun t => -Complex.I * A.γ t) A.c s) := by
  rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact hz (Or.inl ⟨_,param_mem u.br.le x,rfl⟩)
  · exact hz (Or.inr ⟨_,⟨_,param_mem u.cs.le x,rfl⟩,rfl⟩)

private lemma left_off (u : UnitPair A k b s d T) (hz : Z ∉ wingLoopLeft A b s) :
    Z ∉ range (arc A.γ A.c s) ∪ range (arc (fun t => Complex.I * A.γ t) b A.r) := by
  rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
  · exact hz (Or.inl ⟨_,param_mem u.cs.le x,rfl⟩)
  · exact hz (Or.inr ⟨_,⟨_,param_mem u.br.le x,rfl⟩,rfl⟩)

/-- Pass 50's individual tentacle matching, with no prediction avoidance
assumption. The point at which a winding is evaluated must be off the loop. -/
theorem wingLoopJordanBound (u : UnitPair A k b s d T) (n : NoExtra A b s) :
    WingLoopJordanBound A b s :=
  ⟨fun _ hz => (simple_right u n).mem (right_off u hz),
    fun _ hz => (simple_left u n).mem (left_off u hz)⟩

theorem right_sub_mem (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hz : Z ∉ wingLoopRight A b s) (hy : Y ∉ wingLoopRight A b s) :
    wingWindRight A b s Z - wingWindRight A b s Y ∈ ({-1,0,1} : Set ℝ) :=
  (simple_right u n).sub_mem (right_off u hz) (right_off u hy)

theorem left_sub_mem (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hz : Z ∉ wingLoopLeft A b s) (hy : Y ∉ wingLoopLeft A b s) :
    wingWindLeft A b s Z - wingWindLeft A b s Y ∈ ({-1,0,1} : Set ℝ) :=
  (simple_left u n).sub_mem (left_off u hz) (left_off u hy)

private lemma avoid_right {Z : ℂ} (h : ∀ t, A.γ t ≠ Z)
    (ha : ∀ t ∈ Icc A.c s, A.γ t ≠ Complex.I * Z) :
    Z ∉ wingLoopRight A b s := by
  rintro (⟨x,_,e⟩|⟨_,⟨y,hy,rfl⟩,e⟩)
  · exact h x e
  · apply ha y hy
    change -Complex.I * A.γ y = Z at e
    rw [← e, ← mul_assoc]
    simp

private lemma avoid_left {Z : ℂ} (h : ∀ t, A.γ t ≠ Z)
    (ha : ∀ t ∈ Icc b A.r, A.γ t ≠ -Complex.I * Z) :
    Z ∉ wingLoopLeft A b s := by
  rintro (⟨x,_,e⟩|⟨_,⟨y,hy,rfl⟩,e⟩)
  · exact h x e
  · apply ha y hy
    change Complex.I * A.γ y = Z at e
    rw [← e, ← mul_assoc]
    simp

/-- Pass 32's coupling bound when the rotated increments are defined
on clear paths. The unrotated predictions avoid the curve by Reading. -/
theorem jordanLoopBound (u : UnitPair A k b s d T) (n : NoExtra A b s)
    (hr : ∀ t ∈ Icc A.c s,
      A.γ t ≠ Complex.I * P ∧ A.γ t ≠ Complex.I * (P * A.R))
    (hl : ∀ t ∈ Icc b A.r,
      A.γ t ≠ -Complex.I * P ∧ A.γ t ≠ -Complex.I * (P * A.R)) :
    JordanLoopBound A b s := by
  constructor
  · rw [← wingWindRight_sub_eq_coupling u hr]
    exact right_sub_mem u n
      (avoid_right (fun t => (A.off t).1) (fun t h => (hr t h).1))
      (avoid_right (fun t => (A.off t).2) (fun t h => (hr t h).2))
  · rw [← wingWindLeft_sub_eq_coupling u hl]
    exact left_sub_mem u n
      (avoid_left (fun t => (A.off t).1) (fun t h => (hl t h).1))
      (avoid_left (fun t => (A.off t).2) (fun t h => (hl t h).2))

end Wings
end SquarePeg.TwoArcWinding
