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
  rw [one,one_mul,if_neg a.not_ge]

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

end Collar
end SquarePeg.JordanRows
