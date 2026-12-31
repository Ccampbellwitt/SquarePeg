import SquarePeg.DoubleProjection
import SquarePeg.MirrorLoop
import SquarePeg.BandLift
import SquarePeg.SupportCut

/-! Winding under chord replacement and normalized heights on the
two projected annuli. The chord loop need not be simple. -/

noncomputable section
namespace SquarePeg.NearestWinding
open Set Real Mirror
open scoped unitInterval

def mix (p q : ℂ) (t : ℝ) : ℂ := (1-t) • p + t • q

/-- Twice the dot product at m. -/
def pairing (m a p : ℂ) : ℝ := ‖p-m‖^2 + ‖a-m‖^2 - ‖p-a‖^2

theorem pairing_mix (m a p q : ℂ) (t : ℝ) :
    pairing m a (mix p q t) =
      (1-t)*pairing m a p + t*pairing m a q := by
  simp only [pairing, mix, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- For a nearest mark, an acute or right angle excludes a chord
hit on the radius, except possibly at the center itself. -/
theorem radius_chord {a b m z : ℂ} {u t : ℝ}
    (ua : 0 ≤ u) (ub : u ≤ 1) (ta : 0 ≤ t) (tb : t ≤ 1)
    (am : a ≠ m) (bm : b ≠ m)
    (angle : ‖a-b‖^2 ≤ ‖a-m‖^2 + ‖b-m‖^2)
    (da : ‖z-m‖ ≤ ‖z-a‖) (db : ‖z-m‖ ≤ ‖z-b‖)
    (hit : mix a b u = mix m z t) : t = 1 := by
  have half (p q : ℂ) (hp : p ≠ m)
      (bound : ‖p-q‖^2 ≤ ‖p-m‖^2 + ‖q-m‖^2)
      (near : ‖z-m‖ ≤ ‖z-p‖) (v : ℝ) (hv : 0 ≤ v)
      (eq : mix p q v = mix m z t) : 2*(1-v) ≤ t := by
    have h := congrArg (pairing m p) eq
    rw [pairing_mix,pairing_mix] at h
    have pos : 0 < ‖p-m‖^2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hp)) 2
    have aa : pairing m p p = 2*‖p-m‖^2 := by simp [pairing,two_mul]
    have ab : 0 ≤ pairing m p q := by
      unfold pairing
      rw [norm_sub_rev q p]
      linarith
    have az : pairing m p z ≤ ‖p-m‖^2 := by
      unfold pairing
      nlinarith [norm_nonneg (z-m)]
    have mm : pairing m p m = 0 := by simp [pairing,norm_sub_rev m p]
    rw [aa,mm] at h
    apply le_of_mul_le_mul_right _ pos
    linarith [mul_nonneg hv ab, mul_le_mul_of_nonneg_left az ta]
  have l := half a b am angle da u ua hit
  have rev : mix b a (1-u) = mix m z t := by
    rw [← hit]
    simp [mix,add_comm]
  have angle' : ‖b-a‖^2 ≤ ‖b-m‖^2 + ‖a-m‖^2 := by
    rw [norm_sub_rev b a]
    linarith
  have r := half b a bm angle' db (1-u) (by linarith) rev
  linarith

/-- Clear radius implies equal winding at its two ends. -/
theorem move_center (T : Mirror.Loop) (m z : ℂ)
    (clear : ∀ t ∈ Icc (0:ℝ) 1, mix m z t ∉ T.trace) :
    T.total m = T.total z := by
  have edge (u : I → ℂ) (cu : Continuous u) (sub : ∀ s, u s ∈ T.trace) :
      around u m + change (fun t : I => u 1 - mix m z t) =
        change (fun t : I => u 0 - mix m z t) + around u z := by
    let F : I × I → ℂ := fun p => u p.1 - mix m z p.2
    have c : Continuous F := by unfold F mix; fun_prop
    have nz (p : I × I) : F p ≠ 0 :=
      sub_ne_zero.mpr (fun h => clear p.2 p.2.2 (h ▸ sub p.1))
    simpa [F,around,mix] using rectangle c nz
  have a := edge T.U T.cu T.u
  have b := edge T.V T.cv T.v
  rw [T.finish,T.start] at b
  unfold Mirror.Loop.total
  linarith

/-- Argument change on the plane cut along the rightward ray from z. -/
theorem slit_change (u : I → ℂ) (c : Continuous u) (z : ℂ)
    (cut : ∀ s, z - u s ∈ Complex.slitPlane) :
    around u z = Complex.arg (z - u 1) - Complex.arg (z - u 0) := by
  have a : Continuous (fun s => Complex.arg (z - u s)) :=
    continuous_iff_continuousAt.mpr fun s =>
      ContinuousAt.comp' (f := fun t : I => z - u t) (x := s)
        (Complex.continuousAt_arg (cut s)) ((continuous_const (y := z)).sub c).continuousAt
  have k : Clear (fun s => z - u s) :=
    ⟨continuous_const.sub c, fun s => (Complex.mem_slitPlane_iff_arg.mp (cut s)).2⟩
  have r : Reads (fun s => z - u s) (fun s => Complex.arg (z - u s)) :=
    ⟨a,fun _ => rfl⟩
  simpa [around, neg_sub] using k.neg.trans r.eval

/-- Two loops share the long arc U. The second replaces the short
arc by a chord. A nearest point with zero complementary winding
forces a hit of the ray to the right of the center. -/
theorem chord_must_hit (F G : Mirror.Loop) (m z : ℂ)
    (same : G.U = F.U)
    (inside : F.total z ≠ 0) (label : G.total m = 0)
    (sep : z ≠ m) (missing : m ∉ range F.U)
    (near : ∀ s, ‖z-m‖ ≤ ‖z-F.U s‖)
    (angle : ‖F.U 1-F.U 0‖^2 ≤ ‖F.U 1-m‖^2 + ‖F.U 0-m‖^2)
    (chord : ∀ s, G.V s = mix (F.U 1) (F.U 0) s)
    (free : ∀ s, z - F.V s ∈ Complex.slitPlane) :
    ∃ s, z - G.V s ∉ Complex.slitPlane := by
  by_contra! cut
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr sep)
  have clear (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : mix m z t ∉ G.trace := by
    rintro (⟨s,e⟩|⟨s,e⟩)
    · rw [same] at e
      have tp : 0 < t := lt_of_le_of_ne ht.1 (by
        intro h
        rw [← h] at e
        exact missing ⟨s,by simpa [mix] using e⟩)
      have d := near s
      have sub : z - mix m z t = (1-t) • (z-m) := by
        simp only [mix,Complex.real_smul]
        push_cast
        ring
      rw [e,sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)] at d
      nlinarith
    · have last := radius_chord s.2.1 s.2.2 ht.1 ht.2
        (fun h => missing ⟨1,h⟩) (fun h => missing ⟨0,h⟩) angle
        (near 1) (near 0) ((chord s).symm.trans e)
      have h := (Complex.mem_slitPlane_iff_arg.mp (cut s)).2
      rw [last] at e
      exact h (sub_eq_zero.mpr (by simpa [mix] using e.symm))
  have zero := (move_center G m z clear).symm.trans label
  apply inside
  unfold Mirror.Loop.total at zero ⊢
  rw [slit_change G.V G.cv z cut,G.finish,G.start,same] at zero
  rw [slit_change F.V F.cv z free,F.finish,F.start]
  exact zero

/-- At a pivot in the free sector proof the incoming and outgoing
readings are separated by a gap wider than 45 degrees. -/
theorem middle_off_cut {lo hi incoming outgoing q : ℝ}
    (width : hi-lo < 315) (i : lo+360 ≤ incoming)
    (o : outgoing ≤ hi) (base : lo ≤ q)
    (turn : incoming - outgoing = 45 ∨ outgoing - q = 315) : False := by
  rcases turn with h | h <;> linarith

/-- For a chord hit above and weakly right of the middle mark,
the lower vector points right. The two vectors make more than 45 degrees. -/
theorem angle_gap {a b x y t : ℝ} (up : 0 < b) (steep : a < b)
    (down : y ≤ 0) (nz : x ≠ 0 ∨ y ≠ 0)
    (nt : 0 < t) (lt : t < 1) (hit : 0 ≤ t*a + (1-t)*x)
    (dot : 0 ≤ a*x + b*y) :
    0 < x ∧ 0 ≤ a ∧ a*x + b*y < b*x - a*y := by
  have by0 := mul_nonpos_of_nonneg_of_nonpos up.le down
  have xp : 0 < x := by
    by_contra! bad
    rcases lt_or_eq_of_le bad with h | h
    · have an : a ≤ 0 := by
        by_contra! ap
        linarith [mul_neg_of_pos_of_neg ap h]
      linarith [mul_nonpos_of_nonneg_of_nonpos nt.le an,
        mul_neg_of_pos_of_neg (sub_pos.mpr lt) h]
    · have yn := lt_of_le_of_ne down (nz.resolve_left (not_not.mpr h))
      rw [h,mul_zero] at dot
      linarith [mul_neg_of_pos_of_neg up yn]
  have ap : 0 ≤ a := by
    by_contra! an
    linarith [mul_neg_of_neg_of_pos an xp]
  refine ⟨xp,ap,?_⟩
  linarith [mul_lt_mul_of_pos_right steep xp,mul_nonpos_of_nonneg_of_nonpos ap down]

/-- A nonobtuse crossing at the limiting right angle. The upper
vector is (x,y), the lower one is (y,-x). -/
theorem predicted_gap {x y v : ℝ} (vx : 0 ≤ v) (xp : 0 ≤ x)
    (upper : v+x < y) :
    0 < y-x ∧ y-x ≤ v+x+y ∧ v+x ≤ v+x+y ∧ v+y ≤ v+x+y := by
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

section Heights
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A lift in turns on a flattened annulus. The clear top is at t = 0. -/
structure Height (F : X × I → Circle) (h : X × I → ℝ) : Prop where
  cont : Continuous h
  reads : ∀ p, Circle.exp (h p * (2*π)) = F p
  top : ∀ x, h (x,0) = 0

/-- Normalize simultaneously over every point of the annulus by lifting
vertical paths. There is no contractibility assumption on the base. -/
theorem height_exists (F : X × I → Circle) (c : Continuous F)
    (clear : ∀ x, F (x,0) = 1) : ∃ h, Height F h := by
  let g := fun p : (X × I) × I => F (p.1.1,p.1.2 * p.2)
  have cg : Continuous g := by
    have cc : Continuous (fun p : (X × I) × I => (p.1.1,p.1.2 * p.2)) := by
      refine (continuous_fst.comp continuous_fst).prodMk ?_
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    exact c.comp cc
  obtain ⟨l,cl,read,base,last⟩ :=
    Exchange.path_family_lift g cg (by intro p; simp [g,clear])
  refine ⟨fun p => l p 1 / (2*π),last.div_const _,?_,?_⟩
  · intro p
    rw [div_mul_cancel₀ _ (by positivity : (2:ℝ)*π ≠ 0),read]
    simp [g]
  · intro x
    have eq := Support.constant_exp (S := (univ : Set I)) isPreconnected_univ
      (cl (x,0)).continuousOn (v := 1)
      (fun t _ => by rw [read]; simp [g,clear])
      (mem_univ (1:I)) (mem_univ (0:I))
    rw [eq,base,zero_div]

variable {F : X × I → Circle} {h : X × I → ℝ}

theorem Height.integer (H : Height F h) (p : X × I) (off : F p = 1) :
    ∃ n : ℤ, h p = n := by
  obtain ⟨n,e⟩ := Circle.exp_eq_one.mp ((H.reads p).trans off)
  exact ⟨n,mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) e⟩

/-- A connected probe can read an annulus at different witnesses. -/
theorem Height.constant (H : Height F h) {T : Set Y} (conn : IsPreconnected T)
    {p : Y → X × I} (cp : ContinuousOn p T) (off : ∀ y ∈ T, F (p y) = 1)
    {a b : Y} (ha : a ∈ T) (hb : b ∈ T) : h (p a) = h (p b) := by
  have cc : ContinuousOn (fun y => h (p y) * (2*π)) T :=
    (H.cont.comp_continuousOn cp).mul continuousOn_const
  have eq := Support.constant_exp conn cc (v := 1)
    (fun y hy => (H.reads (p y)).trans (off y hy)) ha hb
  exact mul_right_cancel₀ (by positivity : (2:ℝ)*π ≠ 0) eq

/-- The product on a connected probe is determined by two readings
even when the order comparisons use different configurations. -/
theorem probe_weight {G : X × I → Circle} {k : X × I → ℝ}
    (H : Height F h) (K : Height G k) {T : Set Y} (conn : IsPreconnected T)
    {p q : Y → X × I} (cp : ContinuousOn p T) (cq : ContinuousOn q T)
    (dp : ∀ y ∈ T, F (p y) = 1) (sq : ∀ y ∈ T, G (q y) = 1)
    {a b : Y} (ha : a ∈ T) (hb : b ∈ T) :
    ∃ d s : ℤ, h (p a) = d ∧ k (q b) = s ∧
      ∀ y ∈ T, h (p y) * (h (p y) - k (q y)) = ((d * (d-s) : ℤ) : ℝ) := by
  obtain ⟨d,ed⟩ := H.integer _ (dp a ha)
  obtain ⟨s,es⟩ := K.integer _ (sq b hb)
  refine ⟨d,s,ed,es,fun y hy => ?_⟩
  rw [H.constant conn cp dp hy ha,K.constant conn cq sq hy hb,ed,es]
  simp only [Int.cast_mul,Int.cast_sub]

/-- The signed residual is f, and the continuous real extension w is
integral at its zeros. This convention counts upward crossings positively. -/
def phase {A : Type*} (f w : A → ℝ) (x : A) : Circle :=
  if f x ≤ 0 then 1 else Circle.exp (-(w x * (2*π)))

/-- Construct the actual annular phase and its normalized height from
integer multiplicities on a closed set containing the zeros and top.
One may include the probes and the vertical cut in the same closed set. -/
theorem weighted_annulus {B : Type*} [MetricSpace B]
    (f : B × I → ℝ) (cf : Continuous f)
    (S : Set (B × I)) (closed : IsClosed S)
    (zeros : ∀ p, f p = 0 → p ∈ S) (top : ∀ b, (b,0) ∈ S)
    (j : S → ℤ) (cj : Continuous j) :
    ∃ w h : B × I → ℝ, Continuous w ∧ (∀ p : S, w p = (j p : ℝ)) ∧
      Continuous (phase f w) ∧ (∀ p ∈ S, phase f w p = 1) ∧
      Height (phase f w) h := by
  obtain ⟨w,hw⟩ := ContinuousMap.exists_restrict_eq closed
    (⟨fun p => (j p : ℝ), Int.isClosedEmbedding_coe_real.continuous.comp cj⟩ : C(S,ℝ))
  have ew (p : S) : w p = (j p : ℝ) := DFunLike.congr_fun hw p
  have e (p : B × I) (hp : p ∈ S) : Circle.exp (-(w p * (2*π))) = 1 := by
    rw [show w p = (j ⟨p,hp⟩ : ℝ) from ew ⟨p,hp⟩,Circle.exp_neg,
      Circle.exp_int_mul_two_pi,inv_one]
  have c : Continuous (phase f w) := by
    unfold phase
    apply continuous_if_le cf continuous_const continuousOn_const
      (Circle.exp.continuous.comp (w.continuous.mul continuous_const).neg).continuousOn
    exact fun p hp => (e p (zeros p hp)).symm
  have off (p) (hp : p ∈ S) : phase f w p = 1 := by
    unfold phase
    split
    · rfl
    · exact e p hp
  obtain ⟨h,ch⟩ := height_exists _ c (fun b => off _ (top b))
  exact ⟨w,h,w.continuous,ew,c,off,ch⟩

/-- Opposite signs across an isolated row interval give the prescribed
multiplicity, including when the interval contains a continuum of zeros. -/
theorem row_increment {f w : X × I → ℝ} (cf : Continuous f) (cw : Continuous w)
    (H : Height (phase f w) h) (r : I → X × I) (cr : Continuous r)
    (m : ℤ) (same : ∀ t, f (r t) = 0 → w (r t) = m)
    (left : w (r 0) = 0) (right : w (r 1) = 0) :
    h (r 1) - h (r 0) =
      (if f (r 1) ≤ 0 then 0 else (m : ℝ)) -
      (if f (r 0) ≤ 0 then 0 else (m : ℝ)) := by
  let l := fun t => if f (r t) ≤ 0 then (0:ℝ) else (m:ℝ) - w (r t)
  have cl : Continuous l := by
    apply continuous_if_le (cf.comp cr) continuous_const continuousOn_const
      (continuous_const.sub (cw.comp cr)).continuousOn
    intro t ht
    change (0:ℝ) = (m:ℝ) - w (r t)
    rw [same t ht,sub_self]
  have exp (t : I) : Circle.exp (l t * (2*π)) = phase f w (r t) := by
    dsimp only [l,phase]
    split
    · simp
    · rw [sub_mul,Circle.exp_sub,Circle.exp_int_mul_two_pi,Circle.exp_neg,one_div]
  let d := fun t => h (r t)*(2*π) - l t*(2*π)
  have cd : Continuous d :=
    ((H.cont.comp cr).mul continuous_const).sub (cl.mul continuous_const)
  have one (t : I) : Circle.exp (d t) = 1 := by
    unfold d
    rw [Circle.exp_sub,H.reads,exp,div_self']
  have eq : d 1 = d 0 := Support.constant_exp isPreconnected_univ cd.continuousOn
    (v := 1) (fun t _ => one t) (mem_univ _) (mem_univ _)
  simp only [d,l,left,right,sub_zero] at eq
  apply mul_right_cancel₀ two_pi_pos.ne'
  linarith only [eq]

end Heights
end SquarePeg.NearestWinding
