import SquarePeg.CenterRays
import SquarePeg.AlignedIncidence
import SquarePeg.PhaseLocalization

/-!
# A connected family with genuine triples on four prescribed rays

The input is a compact space of marked configurations and an essential
residual phase. The degree argument supplying that input is separate.
The proof keeps the same four marks at each test and imposes no
selection, finiteness or transversality on the radial fibers.
-/
noncomputable section
namespace SquarePeg.CenterPhase

open Set CenterRays RelativePhase AlignedIncidence

variable {M T : Type*} [MetricSpace M] [CompactSpace M] [MetricSpace T] [CompactSpace T]

/-- A compact continuum covering every requested direction. -/
theorem spanning [ConnectedSpace T] {F : M → ℂ} (cf : Continuous F) (nf : ∀ x, F x ≠ 0)
    (ess : Essential ∅ (fun x => bearing (F x))) {v : T → ℂ}
    (cv : Continuous v) (nv : ∀ t, v t ≠ 0) (s : T) :
    ∃ K : Set (T × M), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, ∃ l : ℝ, 0 < l ∧ F p.2 = (l : ℂ) * v p.1) ∧
      ∀ t : T, ∃ x, (t,x) ∈ K := by
  let H := fun p : T × M => bearing (F p.2) / bearing (v p.1) * Circle.exp Real.pi
  have ch : Continuous H :=
    (((continuous_bearing cf nf).comp continuous_snd).div'
      ((continuous_bearing cv nv).comp continuous_fst)).mul continuous_const
  have he : Essential ∅ (fun x => H (s,x)) := by
    apply (essential_iff_of_correction (F := fun x => bearing (F x))
      (l := fun _ => Complex.arg ((Circle.exp Real.pi / bearing (v s) : Circle) : ℂ))
      continuous_const ?_ (by simp)).mp ess
    intro x
    rw [Circle.exp_arg]
    unfold H
    dsimp only
    rw [div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left]
  obtain ⟨K,cp,cn,hit,onto⟩ :=
    spanning_level (a := s) isClosed_empty ch he (by simp) _ Circle.exp_pi_ne_one
  refine ⟨K,cp,cn,?_,onto⟩
  intro p hp
  have eq : bearing (F p.2) = bearing (v p.1) :=
    div_eq_one.mp (mul_right_cancel ((hit p hp).trans (one_mul _).symm))
  have rf : (‖F p.2‖ : ℂ) * (bearing (F p.2) : ℂ) = F p.2 :=
    Complex.norm_mul_exp_arg_mul_I _
  have rv : (‖v p.1‖ : ℂ) * (bearing (v p.1) : ℂ) = v p.1 :=
    Complex.norm_mul_exp_arg_mul_I _
  rw [eq] at rf
  have h := norm_pos_iff.mpr (nv p.1)
  refine ⟨_,div_pos (norm_pos_iff.mpr (nf p.2)) h,?_⟩
  rw [Complex.ofReal_div,div_mul_eq_mul_div,eq_div_iff (Complex.ofReal_ne_zero.mpr h.ne')]
  linear_combination (‖F p.2‖ : ℂ) * rv - (‖v p.1‖ : ℂ) * rf

/-- The scale floor and the four contacts belong to one and the same frame.
The reference point and the unit ray may vary. -/
structure Marks (M : Type*) [MetricSpace M] (G : Set ℂ) (r : ℝ) where
  a : M → ℝ
  b : M → ℝ
  c : M → ℝ
  d : M → ℝ
  O : M → ℂ
  u : M → ℂ
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  co : Continuous O
  cu : Continuous u
  unit : ∀ p, ‖u p‖ = 1
  pos : 0 < r
  lower : ∀ p, r ≤ a p ∧ r ≤ b p ∧ r ≤ c p ∧ r ≤ d p
  mem : ∀ p, O p + u p * first (a p) ∈ G ∧ O p + u p * middle (b p) ∈ G ∧
    O p + u p * CenterRays.next (c p) ∈ G ∧ O p + u p * CenterRays.last (d p) ∈ G

variable {G : Set ℂ} {r : ℝ} (m : Marks M G r)

def x (p : M) := X (m.a p) (m.b p) (m.c p)
def y (p : M) := Y (m.a p) (m.c p) (m.d p)
def residual (p : M) : ℂ := ⟨x m p,y m p⟩

omit [CompactSpace M] in
theorem continuous_x : Continuous (x m) :=
  (continuous_const.mul m.cb).sub (m.ca.add m.cc)
omit [CompactSpace M] in
theorem continuous_y : Continuous (y m) :=
  (m.cc.sub m.ca).sub (continuous_const.mul m.cd)

omit [CompactSpace M] in
theorem continuous_residual : Continuous (residual m) := by
  have e : residual m = fun p => (x m p : ℂ) + (y m p : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp [residual]
  rw [e]
  exact (Complex.continuous_ofReal.comp (continuous_x m)).add
    ((Complex.continuous_ofReal.comp (continuous_y m)).mul continuous_const)

omit [CompactSpace M] in
theorem nonzero (miss : ¬ Exchange.HasCenteredSquare G) (p : M) :
    residual m p ≠ 0 := by
  intro hz
  obtain ⟨a,b,c,d⟩ := m.mem p
  have ne : m.u p ≠ 0 := norm_ne_zero_iff.mp (by rw [m.unit]; norm_num)
  exact miss (CenterRays.zero ne (m.pos.trans_le (m.lower p).1) a b c d
    (congrArg Complex.re hz) (congrArg Complex.im hz))

abbrev Sector := Set.Icc (-1 : ℝ) 2

def request (t : Sector) : ℂ := ⟨1-|t.val|,min t.val 1⟩

theorem continuous_request : Continuous request := by
  have e : request = fun t => ((1-|t.val| : ℝ) : ℂ) +
      ((min t.val 1 : ℝ) : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp [request]
  rw [e]
  fun_prop

theorem request_ne (t : Sector) : request t ≠ 0 := by
  intro h
  have f : 1-|t.val| = 0 := congrArg Complex.re h
  have g : min t.val 1 = 0 := congrArg Complex.im h
  rcases le_total t.val 1 with l|l
  · rw [min_eq_left l] at g
    simp [g] at f
  rw [min_eq_right l] at g
  norm_num at g

def Attains (p : M) (t : ℝ) := ∃ l : ℝ, 0 < l ∧
  x m p = l*(1-|t|) ∧ y m p = l*min t 1

omit [CompactSpace M] in
theorem sector_bound {p : M} {t : ℝ} (ht : t ∈ Sector) (hp : Attains m p t) :
    k*r ≤ m.b p := by
  obtain ⟨l,hl,ex,ey⟩ := hp
  obtain ⟨ha,_,hc,hd⟩ := m.lower p
  unfold x X at ex
  unfold y Y at ey
  have h := mul_le_mul_of_nonneg_left hd k_pos.le
  apply le_of_mul_le_mul_left _ k_pos
  rw [show k*(k*r) = 2*r by linear_combination r*kk]
  rcases le_total t 1 with a|a
  · have hnonneg := mul_nonneg hl.le (sub_nonneg.mpr (abs_le.mpr ⟨ht.1,a⟩))
    linarith only [hnonneg,ha,hc,ex]
  rw [abs_of_nonneg (by linarith : 0 ≤ t)] at ex
  rw [min_eq_right a] at ey
  have hnonneg := mul_nonneg hl.le (sub_nonneg.mpr ht.2)
  linarith only [ex,ey,ha,h,hnonneg,mul_pos k_pos m.pos]

/-- The sector runs from the negative vertical ray to the upper-left diagonal.
All its points keep the first middle mark strictly away from nearest radius. -/
theorem sector (miss : ¬ Exchange.HasCenteredSquare G)
    (ess : Essential ∅ (fun p => bearing (residual m p))) :
    ∃ K : Set M, IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, k*r ≤ m.b p ∧ (0 ≤ x m p ∨ 0 ≤ x m p + y m p)) ∧
      ∀ t ∈ Sector, ∃ p ∈ K, Attains m p t := by
  let s : Sector := ⟨0,by constructor <;> norm_num⟩
  letI : ConnectedSpace Sector := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (by norm_num : (-1:ℝ) ≤ 2))
  obtain ⟨L,cl,cn,mul,onto⟩ := spanning (continuous_residual m) (nonzero m miss) ess
    continuous_request request_ne s
  have att (q : Sector × M) (hq : q ∈ L) : Attains m q.2 q.1.val := by
    obtain ⟨l,hl,h⟩ := mul q hq
    refine ⟨l,hl,?_,?_⟩
    · simpa [residual,request] using congrArg Complex.re h
    simpa [residual,request] using congrArg Complex.im h
  refine ⟨Prod.snd '' L,cl.image continuous_snd,cn.image _ continuous_snd.continuousOn,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    have a := att q hq
    refine ⟨sector_bound m q.1.property a,?_⟩
    obtain ⟨l,hl,ex,ey⟩ := a
    rw [ex,ey]
    rcases le_total q.1.val 1 with g|g
    · exact Or.inl (mul_nonneg hl.le
        (sub_nonneg.mpr (abs_le.mpr ⟨q.1.property.1,g⟩)))
    right
    rw [abs_of_nonneg (by linarith : 0 ≤ q.1.val),min_eq_right g,← mul_add]
    exact mul_nonneg hl.le (by linarith [q.1.property.2])
  intro t ht
  obtain ⟨p,hp⟩ := onto ⟨t,ht⟩
  exact ⟨p,⟨(⟨t,ht⟩,p),hp,rfl⟩,att _ hp⟩

def determinant (p : M) :=
  x m p * (direction (m.a p) (m.b p) (m.c p) (m.d p)).2 -
  y m p * (direction (m.a p) (m.b p) (m.c p) (m.d p)).1

omit [CompactSpace M] in
theorem continuous_det : Continuous (determinant m) :=
  ((continuous_x m).mul (((continuous_const.mul m.cb).add m.ca).add m.cc)).sub
    ((continuous_y m).mul ((continuous_const.mul m.cd).add
      (continuous_const.max (m.cc.sub m.ca))))

omit [CompactSpace M] in
theorem det_zero (miss : ¬ Exchange.HasCenteredSquare G) {p : M}
    (sec : 0 ≤ x m p ∨ 0 ≤ x m p + y m p) (hd : determinant m p = 0) :
    Exceptional (m.a p) (m.b p) (m.c p) (m.d p) := by
  obtain ⟨a,b,c,d⟩ := m.lower p
  have pa := m.pos.trans_le a
  have pb := m.pos.trans_le b
  have pc := m.pos.trans_le c
  have pd := m.pos.trans_le d
  obtain ⟨u,v⟩ := quadrant pa pb pc pd
  unfold determinant at hd
  have eq := sub_eq_zero.mp hd
  apply (ray_iff pa pb pc pd).mpr
  have xp : 0 < x m p := by
    by_contra! x0
    have y0 := nonpos_of_mul_nonpos_left (eq ▸ mul_nonpos_of_nonpos_of_nonneg x0 v.le) u
    have xn : x m p = 0 := by rcases sec with s|s <;> linarith
    have yn : y m p = 0 := by
      rw [xn,zero_mul] at eq
      exact (mul_eq_zero.mp eq.symm).resolve_right u.ne'
    exact nonzero m miss p (Complex.ext xn yn)
  have yp := pos_of_mul_pos_left (eq ▸ mul_pos xp v) u.le
  exact ⟨xp,yp,eq⟩

/-- Five prescribed triangle tests and one balanced test.
The existential quantifiers are separate, but the continuum and scale are common. -/
structure Sections (K : Set M) : Prop where
  abcNeg : ∃ p ∈ K, x m p = 0 ∧ y m p < 0
  cda : ∃ p ∈ K, 0 < x m p ∧ y m p = 0
  bcd : ∃ p ∈ K, 0 < x m p ∧ y m p = x m p
  abcPos : ∃ p ∈ K, x m p = 0 ∧ 0 < y m p
  dab : ∃ p ∈ K, x m p + y m p = 0 ∧ 0 < y m p
  balanced : ∃ p ∈ K, Exceptional (m.a p) (m.b p) (m.c p) (m.d p)

theorem sections (miss : ¬ Exchange.HasCenteredSquare G)
    (ess : Essential ∅ (fun p => bearing (residual m p))) :
    ∃ K : Set M, IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, k*r ≤ m.b p) ∧ Sections m K := by
  obtain ⟨K,ck,cn,bd,onto⟩ := sector m miss ess
  have apos : ∀ p, 0 < (direction (m.a p) (m.b p) (m.c p) (m.d p)).1 ∧
      0 < (direction (m.a p) (m.b p) (m.c p) (m.d p)).2 := by
    intro p
    obtain ⟨a,b,c,d⟩ := m.lower p
    exact quadrant (m.pos.trans_le a) (m.pos.trans_le b) (m.pos.trans_le c) (m.pos.trans_le d)
  obtain ⟨u,hu,l,hl,xu,yu⟩ := onto 0 (by norm_num [Sector])
  obtain ⟨v,hv,j,hj,xv,yv⟩ := onto 1 (by norm_num [Sector])
  norm_num at xu yu xv yv
  have lo : determinant m v ≤ 0 := by
    unfold determinant
    rw [xv,zero_mul,yv]
    exact sub_nonpos.mpr (mul_pos hj (apos v).1).le
  have hi : 0 ≤ determinant m u := by
    unfold determinant
    rw [yu,zero_mul,xu]
    exact sub_nonneg.mpr (mul_pos hl (apos u).2).le
  obtain ⟨z,hz,det⟩ := cn.isPreconnected.intermediate_value hv hu
    (continuous_det m).continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨lo,hi⟩)
  refine ⟨K,ck,cn,fun p hp => (bd p hp).1,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,hp,f,hf,ex,ey⟩ := onto (-1) (by norm_num [Sector])
    norm_num at ex ey
    exact ⟨p,hp,ex,by linarith⟩
  · exact ⟨u,hu,xu.symm ▸ hl,yu⟩
  · obtain ⟨p,hp,f,hf,ex,ey⟩ := onto (1/2) (by norm_num [Sector])
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at ex
    norm_num at ex ey
    exact ⟨p,hp,by linarith,by linarith⟩
  · exact ⟨v,hv,xv,yv.symm ▸ hj⟩
  · obtain ⟨p,hp,f,hf,ex,ey⟩ := onto 2 (by norm_num [Sector])
    norm_num at ex ey
    exact ⟨p,hp,by linarith,by linarith⟩
  exact ⟨z,hz,det_zero m miss (bd z hz).2 det⟩


end SquarePeg.CenterPhase
end
