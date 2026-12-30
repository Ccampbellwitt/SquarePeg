import SquarePeg.CommonSection
import SquarePeg.JordanChart

/-! A common section on an embedded periodic curve. Both signed residuals
come from the same Jordan chart. The section of the transformed loop is
closed by the image of the actual complementary arc. -/
noncomputable section
namespace SquarePeg.JordanRows
open Set Real Mirror PolygonChart RhoAlphaConstruction ChartBundle
  LocalDegree TurningSectors FoldTransport
open scoped unitInterval

variable {γ : ℝ → ℂ}

def line (a b : ℝ) (t : I) := (1-(t:ℝ))*a+(t:ℝ)*b

theorem line_cont (a b : ℝ) : Continuous (line a b) := by unfold line; fun_prop

@[simp] theorem line_start (a b : ℝ) : line a b 0 = a := by simp [line]
@[simp] theorem line_end (a b : ℝ) : line a b 1 = b := by simp [line]

theorem line_mem {a b : ℝ} (h : a ≤ b) (t : I) : line a b t ∈ Icc a b := by
  unfold line
  constructor <;> nlinarith [t.2.1,t.2.2]

def closePath (D : ChartData γ) {p : I → ℝ} (cp : Continuous p) : Mirror.Loop where
  U t := γ (p t)
  V t := γ (line (p 1) (p 0 + 1) t)
  cu := D.cont.comp cp
  cv := D.cont.comp (line_cont _ _)
  start := by rw [line_start]
  finish := by rw [line_end,D.periodic]

/-- Shifting the base parameter of a full circuit preserves argument
change. The two vertical increments agree by periodicity. -/
theorem shift (D : ChartData γ) {q : ℂ} (off : q ∉ range γ) (a : ℝ) :
    change (fun s : I => γ (a+(s:ℝ))-q) = winding γ q * (2*π) := by
  let f (z : I × I) := γ ((z.2:ℝ)*a+(z.1:ℝ))-q
  have c : Continuous f := by unfold f; have := D.cont; fun_prop
  have h := rectangle c (fun z => sub_ne_zero.mpr (fun e => off ⟨_,e⟩))
  have bottom : (fun s => f (s,0)) = (fun s : I => γ s-q) := by funext s; simp [f]
  have top : (fun s => f (s,1)) = (fun s : I => γ (a+(s:ℝ))-q) := by funext s; simp [f]
  have sides : (fun t => f (1,t)) = (fun t => f (0,t)) := by
    funext t
    simp only [f,show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl,add_zero,D.periodic (t.val*a)]
  rw [bottom,top,sides,add_comm (change (fun s : I => γ s-q))] at h
  rw [winding,div_mul_cancel₀ _ two_pi_pos.ne']
  exact (add_left_cancel h).symm

theorem total (D : ChartData γ) {p : I → ℝ} (cp : Continuous p)
    {q : ℂ} (off : q ∉ range γ) :
    (closePath D cp).total q = winding γ q * (2*π) := by
  let f (z : I × I) := γ (line (p z.1) (p 0+(z.1:ℝ)) z.2)-q
  have c : Continuous f := by unfold f line; have := D.cont; fun_prop
  have h := rectangle c (fun z => sub_ne_zero.mpr (fun e => off ⟨_,e⟩))
  have bottom : (fun s => f (s,0)) = (fun s => γ (p s)-q) := by funext s; simp [f]
  have top : (fun s => f (s,1)) = (fun s : I => γ (p 0+(s:ℝ))-q) := by funext s; simp [f]
  have left : (fun t => f (0,t)) = (fun _ : I => γ (p 0)-q) := by
    funext t
    simp only [f,show ((0:I):ℝ) = 0 from rfl,add_zero]
    congr 2
    unfold line
    ring
  rw [bottom,top,left,change_const,zero_add,shift D off] at h
  exact h

/-- Normalization follows from positive orientation of the given chart. -/
theorem reading (D : ChartData γ) {p : I → ℝ} (cp : Continuous p)
    {q : ℂ} (nz : windingRho γ q ≠ 0) :
    q ∉ (closePath D cp).trace ∧
    (closePath D cp).total q = if windingRho γ q ≤ 0 then 0 else 2*π := by
  have off : q ∉ range γ := fun h => nz
    ((LiftRedundancy.windingRho_eq_zero_iff D.cont D.periodic D.inj q).mpr h)
  constructor
  · rintro (⟨t,e⟩|⟨t,e⟩)
    · exact off ⟨p t,e⟩
    · exact off ⟨line (p 1) (p 0+1) t,e⟩
  obtain ⟨O,hO,hw⟩ := (AnchoredChart.chartData_iff_exists_winding_one
    D.cont D.periodic D.inj).mp ⟨D⟩
  have hd := WindingClassification.dichotomy D.cont D.periodic D.inj hO hw
  rw [total D cp off]
  rcases hd q off with zero|one
  · have a := windingRho_neg_of_winding_eq_zero D.cont D.periodic D.inj hd off zero
    rw [zero,zero_mul,if_pos a.le]
  have a := windingRho_pos_of_winding_eq_one D.cont D.periodic D.inj hd off one
  rw [one,one_mul,if_neg (not_le.mpr a)]

def mapped (c : ℂ) (L : Mirror.Loop) : Mirror.Loop where
  U t := predict c (L.U t)
  V t := predict c (L.V t)
  cu := by unfold predict; have := L.cu; fun_prop
  cv := by unfold predict; have := L.cv; fun_prop
  start := by rw [L.start]
  finish := by rw [L.finish]

theorem mapped_around (c q : ℂ) {p : I → ℂ} (cp : Continuous p)
    (off : recover c q ∉ range p) :
    around (fun t => predict c (p t)) q = around p (recover c q) := by
  let k := (1-Complex.I)/2
  have kn : k ≠ 0 := by
    intro e
    have r := congrArg Complex.re e
    norm_num [k,div_eq_mul_inv] at r
  have id : (fun t => predict c (p t) - q) = (fun t => k * (p t - recover c q)) := by
    funext t
    unfold k predict recover
    linear_combination (c/2-q/2) * Complex.I_sq
  have a : Clear (fun _ : I => k) := ⟨continuous_const,fun _ => kn⟩
  have b : Clear (fun t => p t - recover c q) :=
    ⟨cp.sub continuous_const,fun t => sub_ne_zero.mpr fun e => off ⟨t,e⟩⟩
  unfold around
  rw [id,change_mul a b,change_const,zero_add]

theorem mapped_reading (D : ChartData γ) {p : I → ℝ} (cp : Continuous p)
    (c q : ℂ) (nz : windingRho γ (recover c q) ≠ 0) :
    q ∉ (mapped c (closePath D cp)).trace ∧
    (mapped c (closePath D cp)).total q =
      if windingRho γ (recover c q) ≤ 0 then 0 else 2*π := by
  obtain ⟨off,h⟩ := reading D cp nz
  let L := closePath D cp
  constructor
  · rintro (⟨t,e⟩|⟨t,e⟩)
    · exact off (.inl ⟨t,(same_triangle c q (L.U t)).mp e.symm⟩)
    · exact off (.inr ⟨t,(same_triangle c q (L.V t)).mp e.symm⟩)
  change around (fun t => predict c (L.U t)) q + around (fun t => predict c (L.V t)) q = _
  rw [mapped_around c q L.cu (fun a => off (.inl a)),
      mapped_around c q L.cv (fun a => off (.inr a))]
  exact h

/-- An interior parameter of the active arc misses the complement. -/
theorem miss (D : ChartData γ) {p : I → ℝ} (cp : Continuous p)
    {r : ℝ} (lt : p 0 < r) (gt : r < p 1) (len : p 1 ≤ p 0 + 1) (t : I) :
    γ r ≠ (closePath D cp).V t := by
  have b := line_mem len t
  exact D.inj _ _ (gt.trans_le b.1) (by linarith [b.2])

/-- Horizontal coordinate c, and two independent positive gap intervals.
The high gap is at vertical coordinate zero. -/
structure Collar where
  l : ℝ
  r : ℝ
  d : ℝ
  h : ℝ
  s : ℝ
  k : ℝ
  lr : l < r
  pd : 0 < d
  dh : d < h
  uh : h < 1
  ps : 0 < s
  sk : s < k
  uk : k < 1

def leftD (t : I) : Window := (0,t)
def leftS (t : I) : Window := (0,unitInterval.symm t)
theorem cLeftD : Continuous leftD := continuous_const.prodMk continuous_id
theorem cLeftS : Continuous leftS := continuous_const.prodMk unitInterval.continuous_symm

namespace Collar
variable (w : Collar) (D : ChartData γ)

def c (z : Window) := line w.l w.r z.1
def b (z : Window) := w.c z - line w.h w.d z.2
def a (z : Window) := w.c z + line w.k w.s z.2

theorem cc : Continuous w.c := (line_cont _ _).comp continuous_fst
theorem cb : Continuous w.b := w.cc.sub ((line_cont _ _).comp continuous_snd)
theorem ca : Continuous w.a := w.cc.add ((line_cont _ _).comp continuous_snd)

theorem bc (z : Window) : w.b z < w.c z ∧ w.c z < w.b z + 1 := by
  unfold b line
  constructor <;> nlinarith [w.pd,w.uh,w.dh,z.2.2.1,z.2.2.2,
    mul_nonneg z.2.2.1 (sub_nonneg.mpr w.dh.le),
    mul_nonneg (sub_nonneg.mpr z.2.2.2) (sub_nonneg.mpr w.dh.le)]

theorem ac (z : Window) : w.c z < w.a z ∧ w.a z < w.c z + 1 := by
  unfold a line
  constructor <;> nlinarith [w.ps,w.uk,w.sk,z.2.2.1,z.2.2.2,
    mul_nonneg z.2.2.1 (sub_nonneg.mpr w.sk.le),
    mul_nonneg (sub_nonneg.mpr z.2.2.2) (sub_nonneg.mpr w.sk.le)]

@[simp] theorem cd (t) : w.c (leftD t) = w.l := line_start _ _
@[simp] theorem cs (t) : w.c (leftS t) = w.l := line_start _ _

theorem dlen : w.b (leftD 1) ≤ w.b (leftD 0) + 1 := by
  have h := (w.bc (leftD 0)).2
  have k := (w.bc (leftD 1)).1
  rw [w.cd] at h k
  exact (k.trans h).le

theorem slen : w.a (leftS 1) ≤ w.a (leftS 0) + 1 := by
  have h := (w.ac (leftS 0)).1
  have k := (w.ac (leftS 1)).2
  rw [w.cs] at h k
  linarith

def apex (γ : ℝ → ℂ) (z : Window) := predict (γ (w.c z)) (γ (w.b z))
def base (γ : ℝ → ℂ) (z : Window) := recover (γ (w.c z)) (γ (w.a z))
def diag (γ : ℝ → ℂ) (z : Window) := windingRho γ (w.apex γ z)
def side (γ : ℝ → ℂ) (z : Window) := windingRho γ (w.base γ z)

include D in
theorem capex : Continuous (w.apex γ) := by
  have hγ := D.cont
  have c := w.cc
  have b := w.cb
  unfold apex predict
  fun_prop

include D in
theorem cbase : Continuous (w.base γ) := by
  have hγ := D.cont
  have c := w.cc
  have b := w.ca
  unfold base recover
  fun_prop

include D in
theorem cdiag : Continuous (w.diag γ) :=
  (LiftRedundancy.continuous_windingRho D.cont D.periodic D.inj).comp (w.capex D)

include D in
theorem cside : Continuous (w.side γ) :=
  (LiftRedundancy.continuous_windingRho D.cont D.periodic D.inj).comp (w.cbase D)

/-- Both views identify the triangle by B and the real parameter of C. -/
def dKey (γ : ℝ → ℂ) (z : Zeros (w.diag γ)) := (γ (w.b z),w.c z)
def sKey (γ : ℝ → ℂ) (z : Zeros (w.side γ)) := (w.base γ z,w.c z)
def triangles (γ : ℝ → ℂ) := range (w.dKey γ) ∪ range (w.sKey γ)
abbrev Keys (γ : ℝ → ℂ) := ↥(w.triangles γ)

def kd (γ : ℝ → ℂ) (z : Zeros (w.diag γ)) : w.Keys γ :=
  ⟨w.dKey γ z,.inl ⟨z,rfl⟩⟩
def ks (γ : ℝ → ℂ) (z : Zeros (w.side γ)) : w.Keys γ :=
  ⟨w.sKey γ z,.inr ⟨z,rfl⟩⟩

include D in
theorem ckd : Continuous (w.kd γ) :=
  (((D.cont.comp w.cb).prodMk w.cc).comp continuous_subtype_val).subtype_mk _

include D in
theorem cks : Continuous (w.ks γ) :=
  (((w.cbase D).prodMk w.cc).comp continuous_subtype_val).subtype_mk _

/-- The physical collar conditions. Every selected point on the common
slice has its other parameter strictly within the opposite gap interval. -/
structure ClearFor (γ : ℝ → ℂ) (selected : Set (w.Keys γ)) : Prop where
  offD : ∀ z : Zeros (w.diag γ), w.kd γ z ∈ selected →
    z.val.2 ≠ 0 ∧ z.val.1 ≠ 1 ∧ (z.val.1 = 0 → z.val.2 ≠ 1)
  offS : ∀ z : Zeros (w.side γ), w.ks γ z ∈ selected →
    z.val.2 ≠ 0 ∧ z.val.1 ≠ 1 ∧ (z.val.1 = 0 → z.val.2 ≠ 1)
  inS : ∀ t (h : w.diag γ (leftD t) = 0), w.kd γ ⟨leftD t,h⟩ ∈ selected →
    ∃ r ∈ Ioo (w.a (leftS 0)) (w.a (leftS 1)), γ r = w.apex γ (leftD t)
  inD : ∀ u (h : w.side γ (leftS u) = 0), w.ks γ ⟨leftS u,h⟩ ∈ selected →
    ∃ r ∈ Ioo (w.b (leftD 0)) (w.b (leftD 1)), γ r = w.base γ (leftS u)


structure WeightData (γ : ℝ → ℂ) where
  selected : Set (w.Keys γ)
  clear : w.ClearFor γ selected
  m : w.Keys γ → ℤ
  cm : Continuous m
  support : ∀ x, m x ≠ 0 → x ∈ selected

namespace WeightData
variable {w} (m : w.WeightData γ)

def jd (z : Zeros (w.diag γ)) := m.m (w.kd γ z)
def js (z : Zeros (w.side γ)) := m.m (w.ks γ z)

def diagonal (D : ChartData γ) : SectionData where
  L := mapped (γ w.l) (closePath D (w.cb.comp cLeftD))
  f := w.diag γ
  cf := w.cdiag D
  j := m.jd
  cj := m.cm.comp (w.ckd D)
  high z e := by
    by_contra h
    exact (m.clear.offD z (m.support _ h)).1 e
  wall z e := by
    by_contra h
    exact (m.clear.offD z (m.support _ h)).2.1 e
  p := leftD
  cp := cLeftD
  ends t edge h := by
    by_contra ne
    have a := m.clear.offD ⟨leftD t,h⟩ (m.support _ ne)
    exact edge.elim a.1 (a.2.2 rfl)

def lateral (D : ChartData γ) : SectionData where
  L := closePath D (w.ca.comp cLeftS)
  f := w.side γ
  cf := w.cside D
  j := m.js
  cj := m.cm.comp (w.cks D)
  high z e := by
    by_contra h
    exact (m.clear.offS z (m.support _ h)).1 e
  wall z e := by
    by_contra h
    exact (m.clear.offS z (m.support _ h)).2.1 e
  p := leftS
  cp := cLeftS
  ends t edge h := by
    by_contra ne
    have a := m.clear.offS ⟨leftS t,h⟩ (m.support _ ne)
    rcases edge with rfl|rfl
    · exact a.2.2 rfl unitInterval.symm_zero
    exact a.1 unitInterval.symm_one

theorem diagonal_inside (D : ChartData γ) :
    (m.diagonal D).ReadsInside (m.lateral D) := by
  intro t nz
  change windingRho γ (predict (γ (w.c (leftD t))) (γ (w.b (leftD t)))) ≠ 0 at nz
  rw [w.cd] at nz
  change _ ∧ _ = if windingRho γ (predict (γ (w.c (leftD t))) (γ (w.b (leftD t)))) ≤ 0 then 0 else 2*π
  rw [w.cd]
  exact reading D (w.ca.comp cLeftS) nz

theorem lateral_inside (D : ChartData γ) :
    (m.lateral D).ReadsInside (m.diagonal D) := by
  intro t nz
  change windingRho γ (recover (γ (w.c (leftS t))) (γ (w.a (leftS t)))) ≠ 0 at nz
  rw [w.cs] at nz
  change _ ∧ _ = if windingRho γ (recover (γ (w.c (leftS t))) (γ (w.a (leftS t)))) ≤ 0 then 0 else 2*π
  rw [w.cs]
  exact mapped_reading D (w.cb.comp cLeftD) (γ w.l) _ nz

theorem agreement (D : ChartData γ) : (m.diagonal D).Agrees (m.lateral D) := by
  have zd (t) (a : (m.diagonal D).L.U t ∈ (m.lateral D).L.trace) :
      w.diag γ (leftD t) = 0 := by
    by_contra ne
    exact (m.diagonal_inside D t ne).1 a
  have zs (u) (a : (m.lateral D).L.U u ∈ (m.diagonal D).L.trace) :
      w.side γ (leftS u) = 0 := by
    by_contra ne
    exact (m.lateral_inside D u ne).1 a
  refine ⟨?_,?_,?_⟩
  · intro t u eq
    have x := zd t (eq.symm ▸ (m.lateral D).L.u u)
    have y := zs u (eq ▸ (m.diagonal D).L.u t)
    refine ⟨x,y,?_⟩
    change m.m (w.kd γ ⟨leftD t,x⟩) = m.m (w.ks γ ⟨leftS u,y⟩)
    apply congrArg m.m
    apply Subtype.ext
    change (γ (w.b (leftD t)),w.c (leftD t)) =
      (recover (γ (w.c (leftS u))) (γ (w.a (leftS u))),w.c (leftS u))
    rw [w.cd,w.cs]
    exact Prod.ext ((same_triangle _ _ _).mp eq.symm) rfl
  · intro t u eq
    have x := zd t (eq.symm ▸ (m.lateral D).L.v u)
    refine ⟨x,?_⟩
    by_contra ne
    obtain ⟨r,hr,e⟩ := m.clear.inS t x (m.support _ ne)
    rw [apex,w.cd] at e
    exact miss D (w.ca.comp cLeftS) hr.1 hr.2 w.slen u (e.trans eq)
  intro t u eq
  have y := zs u (eq ▸ (m.diagonal D).L.v t)
  refine ⟨y,?_⟩
  by_contra ne
  obtain ⟨r,hr,e⟩ := m.clear.inD u y (m.support _ ne)
  rw [base,w.cs] at e
  have b := (same_triangle (γ w.l) (γ (w.a (leftS u)))
    ((closePath D (w.cb.comp cLeftD)).V t)).mp eq.symm
  exact miss D (w.cb.comp cLeftD) hr.1 hr.2 w.dlen t (e.trans b.symm)

/-- The actual Jordan tests on two independent low gap rows agree. -/
theorem jordan_rows (D : ChartData γ) :
    degree (w.cdiag D) (m.cm.comp (w.ckd D)) low_cont =
    degree (w.cside D) (m.cm.comp (w.cks D)) low_cont := by
  apply SectionData.common_section (m.diagonal D) (m.lateral D) rfl rfl
    (Prod.ext rfl unitInterval.symm_zero) (Prod.ext rfl unitInterval.symm_one)
    (m.diagonal_inside D) (m.lateral_inside D) (m.agreement D)

end WeightData

include D in
theorem key_pair (x : w.Keys γ) : x.val.1 ∈ range γ ∧ x.val.1 ≠ γ x.val.2 := by
  rcases x with ⟨u,(⟨z,rfl⟩|⟨z,rfl⟩)⟩
  · exact ⟨mem_range_self _,D.inj _ _ (w.bc z).1 (w.bc z).2⟩
  refine ⟨(LiftRedundancy.windingRho_eq_zero_iff D.cont D.periodic D.inj _).mp z.property,?_⟩
  change recover (γ (w.c z)) (γ (w.a z)) ≠ γ (w.c z)
  intro e
  have h := (same_triangle (γ (w.c z)) (γ (w.a z)) (γ (w.c z))).mpr e.symm
  have k : predict (γ (w.c z)) (γ (w.c z)) = γ (w.c z) := by unfold predict; ring
  exact D.inj _ _ (w.ac z).1 (w.ac z).2 (h.trans k).symm

def gap (D : ChartData γ) (x : w.Keys γ) :=
  D.χ x.val.1 (γ x.val.2) - D.χ (γ x.val.2) x.val.1 + 1/2

theorem gap_cont (D : ChartData γ) : Continuous (w.gap D) := by
  have hc : Continuous (fun x : w.Keys γ => γ x.val.2) :=
    D.cont.comp (continuous_snd.comp continuous_subtype_val)
  have hb : Continuous (fun x : w.Keys γ => x.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have a : Continuous (fun x : w.Keys γ => D.χ x.val.1 (γ x.val.2)) :=
    D.χcont.comp_continuous (hb.prodMk hc) (fun x =>
      ⟨D.ext_range (w.key_pair D x).1,mem_range_self _,(w.key_pair D x).2⟩)
  have b : Continuous (fun x : w.Keys γ => D.χ (γ x.val.2) x.val.1) :=
    D.χcont.comp_continuous (hc.prodMk hb) (fun x =>
      ⟨D.ext_range (mem_range_self _),(w.key_pair D x).1,(w.key_pair D x).2.symm⟩)
  exact (a.sub b).add continuous_const

def X (D : ChartData γ) (x : w.Keys γ × I) :=
  γ (x.1.val.2 - (1 - (x.2:ℝ)) * w.gap D x.1)

theorem X_diag (D : ChartData γ) (z : Zeros (w.diag γ)) (t : I) :
    w.X D (w.kd γ z,t) = γ (line (w.b z) (w.c z) t) := by
  have e : w.gap D (w.kd γ z) = w.c z - w.b z := D.gap_eq (w.bc z).1 (w.bc z).2
  change γ (w.c z - (1-(t:ℝ)) * w.gap D (w.kd γ z)) = _
  rw [e]
  congr 1
  unfold line
  ring

/-- The third residual det(Q-A,X-A) over the union of the actual
base zeros, with Q = B+C-A. -/
def marker (D : ChartData γ) (x : w.Keys γ × I) : ℝ :=
  let B := x.1.val.1
  let C := γ x.1.val.2
  let A := predict C B
  let Q := B+C-A
  (Q-A).re * (w.X D x-A).im - (Q-A).im * (w.X D x-A).re

theorem marker_cont (D : ChartData γ) : Continuous (w.marker D) := by
  have hc := D.cont
  have hg := w.gap_cont D
  unfold marker X predict
  fun_prop

def chosen (D : ChartData γ) (U : Set (Zeros (w.marker D))) : Set (w.Keys γ) :=
  (fun z : Zeros (w.marker D) => z.val.1) '' U

def weights (D : ChartData γ) {U : Set (Zeros (w.marker D))} (cl : IsClopen U)
    (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (clear : w.ClearFor γ (w.chosen D U)) : w.WeightData γ where
  selected := w.chosen D U
  clear := clear
  m x := DiagonalFibers.mass (w.marker_cont D) x U
  cm := by
    simp_rw [fun x => DiagonalFibers.mass_eq (w.marker_cont D) x cl]
    exact marked_degree (w.marker_cont D) cl ends
  support x ne := by
    by_contra h
    have empty : DiagonalFibers.includeRoot (w.marker D) x ⁻¹' U = ∅ :=
      eq_empty_of_forall_notMem (fun z hz => h ⟨_,hz,rfl⟩)
    apply ne
    unfold DiagonalFibers.mass
    rw [empty]
    exact Weight.empty _

/-- For a single clopen part of the joint determinant roots, use its
own signed fiber degree on both Jordan windows. -/
theorem jordan_marked_compare (D : ChartData γ) {U : Set (Zeros (w.marker D))}
    (cl : IsClopen U) (ends : ∀ z ∈ U, z.val.2 ≠ 0 ∧ z.val.2 ≠ 1)
    (clear : w.ClearFor γ (w.chosen D U)) :
    let m := w.weights D cl ends clear
    degree (w.cdiag D) (m.cm.comp (w.ckd D)) low_cont =
    degree (w.cside D) (m.cm.comp (w.cks D)) low_cont :=
  (w.weights D cl ends clear).jordan_rows D

end Collar
end SquarePeg.JordanRows
