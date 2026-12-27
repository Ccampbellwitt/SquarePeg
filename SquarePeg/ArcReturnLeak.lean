import SquarePeg.ArcReturnWidth

/-! A quantitative alternative to a dividing chord. The two arcs may cross
the axis within a quadratic allowance, even arbitrarily close to an end. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real AlignedIncidence Filter
open scoped Topology

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {k : ℝ} {b : Bool} {m z : Circle}

/-- The closed lens is implied by two unit disks at the endpoints of a
normalized diameter. The parabolic bounds alone suffice. -/
structure LeakLens (γ : Circle → ℂ) : Prop where
  start : γ 1 = 0
  finish : γ west = 1
  bounds : ∀ w, (γ w).im ^ 2 ≤ 2 * (γ w).re ∧ (γ w).im ^ 2 ≤ 2 * (1 - (γ w).re)
  lower : ∀ w, 0 ≤ py w → ∀ b, 16 * (γ w).im ≤ (run b (γ w)) ^ 2
  upper : ∀ w, py w ≤ 0 → ∀ b, -16 * (γ w).im ≤ (run b (γ w)) ^ 2

def OpenLens (ρ : ℂ → ℝ) :=
  ∀ Q, 0 < ρ Q → Q.im ^ 2 < 2 * Q.re ∧ Q.im ^ 2 < 2 * (1 - Q.re)

theorem LeakLens.slab (s : LeakLens γ) (w : Circle) :
    0 ≤ (γ w).re ∧ (γ w).re ≤ 1 := by
  obtain ⟨a,b⟩ := s.bounds w
  constructor <;> linarith [sq_nonneg (γ w).im]

theorem LeakLens.inside (s : LeakLens γ) (c : Continuous γ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) : OpenLens ρ := by
  intro Q h
  obtain ⟨w,e,g⟩ : ∃ w, (γ w).re = Q.re ∧ Q.im ^ 2 < (γ w).im ^ 2 := by
    rcases le_total 0 Q.im with a|a
    · obtain ⟨_,⟨w,rfl⟩,e,g⟩ := vertical_hit c pos bd h true true
      change Q.im < (γ w).im at g
      exact ⟨w,e,by nlinarith⟩
    obtain ⟨_,⟨w,rfl⟩,e,g⟩ := vertical_hit c pos bd h true false
    change -Q.im < -(γ w).im at g
    exact ⟨w,e,by nlinarith⟩
  obtain ⟨a,d⟩ := s.bounds w
  rw [e] at a d
  exact ⟨g.trans_le a, g.trans_le d⟩

theorem leak_no_axis (s : LeakLens γ) (o : OpenLens ρ)
    {z w : Circle} (a : Inner ρ k (γ z) (γ w))
    (det : px z * py w - py z * px w ≤ 0) :
    py z ≠ 0 ∧ py w ≠ 0 := by
  obtain ⟨u,v⟩ := o _ a.1
  obtain ⟨r,t⟩ := o _ a.2.1
  constructor
  · intro n
    rcases on_axis n with rfl|rfl
    · simp [px,py] at det
      have e := s.upper w (by simpa [py] using det) true
      rw [s.start] at u
      simp [run,third] at u e
      nlinarith [sq_nonneg (γ w).re]
    · simp [px,py] at det
      have e := s.lower w (by simpa [py] using det) false
      rw [s.finish] at v
      simp [run,third] at v e
      nlinarith [sq_nonneg (1-(γ w).re)]
  intro n
  rcases on_axis n with rfl|rfl
  · simp [px,py] at det
    have e := s.lower z (by simpa [py] using det) true
    rw [s.start] at r
    simp [run,fourth] at r e
    nlinarith [sq_nonneg (γ z).re]
  · simp [px,py] at det
    have e := s.upper z (by simpa [py] using det) false
    rw [s.finish] at t
    simp [run,fourth] at t e
    nlinarith [sq_nonneg (1-(γ z).re)]


/- Repeat the connected-family selection of SlabBand and SlabLimits with
the new cut exclusion. All parameter and compactness arguments are unchanged. -/
theorem leak_directed_band (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    (s : LeakLens γ) (o : OpenLens ρ) {r : ℝ} (rh : 1/2 ≤ r) (rp : r < 1) :
    ∃ (b : Bool) (m z : Circle) (K : Set (Circle × Circle)), InsidePairs γ ρ k b K ∧
      (m,rot m (1/2)) ∈ K ∧ (z,rot z r) ∈ K := by
  obtain ⟨S,cn,ok,onto⟩ := upper_band c inj cr bd miss wrap kp rh rp
  let J := Icc ((1:ℝ)/2) r
  let f := fun p : J × Circle => (p.2,rot p.2 p.1.val)
  have cf : Continuous f := continuous_snd.prodMk
    (rot_c continuous_snd (continuous_subtype_val.comp continuous_fst))
  have cc := cn.image f cf.continuousOn
  obtain ⟨m,hm⟩ := onto ⟨_,le_rfl,rh⟩
  obtain ⟨z,hz⟩ := onto ⟨_,rh,le_rfl⟩
  have mid : (m,rot m (1/2)) ∈ f '' S := ⟨_,hm,rfl⟩
  have a (p : Circle × Circle) (hp : p ∈ f '' S) :
      Inner ρ k (γ p.1) (γ p.2) ∧ px p.1 * py p.2 - py p.1 * px p.2 ≤ 0 := by
    obtain ⟨q,hq,rfl⟩ := hp
    refine ⟨ok q hq,?_⟩
    simp only [f,chord_eq]
    exact sine_sign q.1.property.1 (q.1.property.2.trans_lt rp)
  obtain ⟨b,h⟩ := choose_order cc (fun p hp => leak_no_axis s o (a p hp).1 (a p hp).2) mid
  exact ⟨b,m,z,_,⟨cc,fun p hp => ⟨h p hp,a p hp⟩⟩,mid,⟨_,hz,rfl⟩⟩

theorem leak_reach (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k)
    (s : LeakLens γ) (o : OpenLens ρ) :
    ∃ b m z, Reaches γ ρ k b m z := by
  let e := fun n : ℕ => (1 / ((n:ℝ)+1))/2
  let r := fun n => 1-e n
  have hp (n : ℕ) : r n < 1 := by
    have p : 0 < e n := by unfold e; positivity
    unfold r; linarith
  have hh (n : ℕ) : 1/2 ≤ r n := by
    have p : e n ≤ 1/2 :=
      div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
        (by simp)) (by norm_num)
    unfold r; linarith
  choose b m z K hk using fun n => leak_directed_band c inj cr bd miss wrap kp s o (hh n) (hp n)
  obtain ⟨u,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq
    (fun n => mem_univ (b n,m n,z n))
  have lim1 : Tendsto (fun n => b (φ n)) atTop (𝓝 u.1) := lim.fst_nhds
  have eb := lim1.eventually (isOpen_discrete {u.1} |>.eventually_mem (mem_singleton _))
  have ed : Tendsto (e ∘ φ) atTop (𝓝 0) := by
    simpa [e,Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.div_const (2:ℝ)).comp hφ.tendsto_atTop
  have rd : Tendsto (r ∘ φ) atTop (𝓝 1) := by
    simpa [r,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub ed
  have f : Continuous fun p : Circle × ℝ => rot p.1 p.2 := rot_c continuous_fst continuous_snd
  have vd : Tendsto (fun n => rot (z (φ n)) (r (φ n))) atTop (𝓝 u.2.2) := by
    have w := (f.tendsto (u.2.2,1)).comp (lim.snd_nhds.snd_nhds.prodMk_nhds rd)
    simpa [Function.comp_def,rot,Circle.exp_two_pi] using w
  have h := lim.snd_nhds.fst_nhds.prodMk_nhds (lim.snd_nhds.snd_nhds.prodMk_nhds vd)
  refine ⟨u.1,u.2.1,u.2.2,fun δ dp => ?_⟩
  obtain ⟨n,en,hn⟩ := (eb.and (Metric.tendsto_nhds.mp h δ dp)).exists
  change b (φ n) = u.1 at en
  rw [← en]
  exact ⟨_,_,_,_,(hk (φ n)).1,(hk (φ n)).2.1,(hk (φ n)).2.2,hn⟩

theorem Reaches.leak_mid_off (h : Reaches γ ρ k b m z)
    (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (s : LeakLens γ) (o : OpenLens ρ) :
    py m ≠ 0 := by
  let F := fun a : Circle => ρ (third (γ a) (γ (rot a (1/2))))
  let G := fun a : Circle => ρ (fourth (γ a) (γ (rot a (1/2))))
  have cv := c.comp (rot_c (continuous_id (X := Circle)) (continuous_const (y := (1:ℝ)/2)))
  have base := (continuous_const (y := Complex.I)).mul (cv.sub c)
  have cF : Continuous F := cr.comp (c.add base)
  have cG : Continuous G := cr.comp (cv.add base)
  let S := {p : Circle × Circle × Circle | (0 ≤ F p.1 ∧ 0 ≤ G p.1) ∧ G p.1 = k * F p.1}
  have cl : IsClosed S := ((isClosed_le continuous_const (cF.comp continuous_fst)).inter
    (isClosed_le continuous_const (cG.comp continuous_fst))).inter
    (isClosed_eq (cG.comp continuous_fst) (continuous_const.mul (cF.comp continuous_fst)))
  have ok : (m,z,z) ∈ S := by
    apply h.closed cl
    intro a v r K u i _
    obtain ⟨f,g,e⟩ := (u.2 _ i).2.1
    exact ⟨⟨f.le,g.le⟩,e⟩
  have e : G m = k * F m := ok.2
  have fp : 0 < F m := lt_of_le_of_ne ok.1.1 (by
    intro q
    have a : G m = 0 := by rw [e,← q,mul_zero]
    exact miss (exact_corner (mem_range_self _) (mem_range_self _)
      (inj.ne (rot_ne m (by constructor <;> norm_num))) ((bd _).mp q.symm) ((bd _).mp a)))
  have kp : 0 < k := by
    obtain ⟨_,_,_,_,u,i,_⟩ := h 1 one_pos
    obtain ⟨f,g,t⟩ := (u.2 _ i).2.1
    rw [t] at g
    exact pos_of_mul_pos_left g f.le
  have gp : 0 < G m := by rw [e]; exact mul_pos kp fp
  have det : px m * py (rot m (1/2)) - py m * px (rot m (1/2)) ≤ 0 := by
    rw [chord_eq]; exact sine_sign le_rfl (by norm_num)
  exact (leak_no_axis s o (k := k) (z := m) (w := rot m (1/2)) ⟨fp,gp,e⟩ det).1

theorem leak_near_coverage (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (kp : 0 < k) (s : LeakLens γ) :
    ∃ (b : Bool) (d : ℝ), d < 1 ∧
      ∀ w, py w ≠ 0 → d < toward b w → UsedNear γ ρ k b w := by
  have o := s.inside c pos bd
  obtain ⟨b,m,z,h⟩ := leak_reach c inj cr bd miss wrap kp s o
  exact ⟨b,_,toward_abs b _ (h.leak_mid_off c inj cr bd miss s o),fun _ n a => h.uses n a⟩

/-- A single translated corner. The first height a and the opposite height d
are signed. A crossing of the axis is permitted. -/
theorem leak_scalar {u v a d : ℝ}
    (up : 0 ≤ u) (vp : 0 ≤ v) (vo : v ≤ 1)
    (al : -16*a ≤ u^2) (dl : -16*d ≤ v^2)
    (inward : (v-u-a)^2 < 2 * (u-a-d)) : |a| < u + u^2 := by
  have p : a < u-d := by linarith [sq_nonneg (v-u-a)]
  have h : a < u+u^2 := by
    by_cases small : a < u
    · linarith [sq_nonneg u]
    have f : v-u-a < 3*v/8 := by
      by_contra! bad
      have pair : 0 ≤ (v-u-a-3*v/8) * (v-u-a+3*v/8) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg v]
    have aux : v^2 ≤ v := by nlinarith
    have q : v < 4*u := by linarith
    nlinarith [mul_pos (sub_pos.mpr q) (show 0 < 4*u+v by linarith)]
  have u0 : 0 < u := by
    by_contra! e
    have eq : u = 0 := le_antisymm e up
    rw [eq] at h al
    nlinarith
  exact abs_lt.mpr ⟨by linarith [sq_nonneg u],h⟩

theorem leak_narrow {w : Circle} (s : LeakLens γ) (o : OpenLens ρ)
    (h : UsedNear γ ρ k b w) :
    |(γ w).im| < run b (γ w) + (run b (γ w))^2 := by
  obtain ⟨⟨z,v⟩,d,i,e⟩ := h
  change Inner ρ k (γ z) (γ v) at i
  change z = w ∨ v = w at e
  obtain ⟨uz,oz⟩ := s.slab z
  obtain ⟨uv,ov⟩ := s.slab v
  cases b
  · change py z < 0 ∧ 0 < py v at d
    have y := (o _ i.1).2
    have q := (o _ i.2.1).2
    have a := s.upper z d.1.le false
    have g := s.lower v d.2.le false
    simp only [run,Bool.false_eq_true,if_false,third,fourth,Complex.add_re,Complex.add_im,
      Complex.I_mul_im,Complex.I_mul_re,Complex.sub_im,Complex.sub_re] at y q a g
    rcases e with rfl|rfl
    · exact leak_scalar (u := 1 - (γ z).re) (d := -(γ v).im) (v := 1 - (γ v).re)
        (by linarith) (by linarith) (by linarith) a (by linarith) (by nlinarith only [y])
    rw [← abs_neg (γ v).im]
    exact leak_scalar (u := 1 - (γ v).re) (d := (γ z).im) (v := 1 - (γ z).re)
      (by linarith) (by linarith) (by linarith) (by linarith) a (by nlinarith only [q])
  change 0 < py z ∧ py v < 0 at d
  have y := (o _ i.1).1
  have q := (o _ i.2.1).1
  have a := s.lower z d.1.le true
  have g := s.upper v d.2.le true
  simp only [run,if_true,third,fourth,Complex.add_re,Complex.add_im,Complex.I_mul_im,
    Complex.I_mul_re,Complex.sub_im,Complex.sub_re] at y q a g
  rcases e with rfl|rfl
  · rw [← abs_neg (γ z).im]
    exact leak_scalar (u := (γ z).re) (d := (γ v).im) uz uv ov (by linarith) g (by nlinarith only [y])
  exact leak_scalar (u := (γ v).re) (d := -(γ z).im) uv uz oz g (by linarith) (by nlinarith only [q])

def LeakWide (γ : Circle → ℂ) (b : Bool) :=
  ∀ d : ℝ, d < 1 → ∃ w, py w ≠ 0 ∧ d < toward b w ∧
    run b (γ w) + (run b (γ w))^2 ≤ |(γ w).im|

theorem square_of_leak_lens (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : LeakLens γ)
    (left : LeakWide γ true) (right : LeakWide γ false) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨b,d,hd,all⟩ := leak_near_coverage c inj cr pos bd miss (wrap miss) one_pos s
  have big : LeakWide γ b := by cases b <;> assumption
  obtain ⟨w,n,a,m⟩ := big d hd
  exact (not_le.mpr (leak_narrow s (s.inside c pos bd) (all w n a))) m

/-- A normalized diameter supplies the two parabolic bounds. -/
theorem leak_diameter_bounds (start : γ 1 = 0) (finish : γ west = 1)
    (diam : ∀ z w, dist (γ z) (γ w) ≤ 1) (v : Circle) :
    (γ v).im ^ 2 ≤ 2 * (γ v).re ∧ (γ v).im ^ 2 ≤ 2 * (1 - (γ v).re) := by
  have h (w : Circle) : Complex.normSq (γ v - γ w) ≤ 1 := by
    have s := diam v w
    rw [dist_eq_norm] at s
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg (γ v - γ w)]
  have e := h 1
  have g := h west
  rw [start,sub_zero,Complex.normSq_apply] at e
  rw [finish,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,sub_zero] at g
  constructor
  · nlinarith [sq_nonneg (γ v).re]
  · nlinarith [sq_nonneg (1-(γ v).re)]

theorem square_of_diameter_leak (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (start : γ 1 = 0) (finish : γ west = 1) (diam : ∀ z w, dist (γ z) (γ w) ≤ 1)
    (lower : ∀ w, 0 ≤ py w → ∀ b, 16 * (γ w).im ≤ (run b (γ w)) ^ 2)
    (upper : ∀ w, py w ≤ 0 → ∀ b, -16 * (γ w).im ≤ (run b (γ w)) ^ 2)
    (left : LeakWide γ true) (right : LeakWide γ false) :
    Exchange.HasCenteredSquare (range γ) :=
  square_of_leak_lens c inj cr pos bd wrap
    ⟨start,finish,leak_diameter_bounds start finish diam,lower,upper⟩ left right

end SquarePeg.ArcReturn
