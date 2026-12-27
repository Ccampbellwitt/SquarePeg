import SquarePeg.ShortRectangles

/-!
# Deforming the midpoint equation

The four pieces of the index cycle have a fixed frame multiplying the
defect. Keeping the frame allows both equations to change. It suffices
to exclude consecutive coincidences at zeros of the first equation
and simultaneous zeros of the two equations.
-/

noncomputable section
namespace SquarePeg.MovingDefect
open Set Real ChartBundle PolygonChart DiagonalMeans Grid InvariantFour
  BalancedContinuum BalancedCoverage GapSlice GapCycle TurnIndex Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {β s : ℝ} {p : Box} {q : Four}

def slots (γ : ℝ → ℂ) (β : ℝ) : Set Four :=
  {q | ∃ s p, quad γ s β p = q}

theorem compact_slots (D : ChartData γ) (β : ℝ) : IsCompact (slots γ β) := by
  let v : Cube → Four := fun x => quad γ x.1 β x.2
  have cv : Continuous v := by
    have hc := D.cont
    unfold v quad a b c d
    fun_prop
  have e : slots γ β = range v := by
    ext q
    constructor
    · rintro ⟨s,p,hp⟩
      let t : I := ⟨Int.fract s,unitInterval.fract_mem s⟩
      refine ⟨(t,p),?_⟩
      change quad γ (Int.fract s) β p = q
      rw [← quad_period D _ _ p ⌊s⌋,Int.fract_add_floor,hp]
    · rintro ⟨x,rfl⟩
      exact ⟨x.1,x.2,rfl⟩
  rw [e]
  exact isCompact_range cv

def Free (q : Four) : Prop :=
  q.1.1 ≠ q.1.2 ∧ q.1.2 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.2.2 ≠ q.1.1

theorem free_open : IsOpen {q | Free q} :=
  (isOpen_ne_fun continuous_fst.fst continuous_fst.snd).inter
    ((isOpen_ne_fun continuous_fst.snd continuous_snd.fst).inter
      ((isOpen_ne_fun continuous_snd.fst continuous_snd.snd).inter
        (isOpen_ne_fun continuous_snd.snd continuous_fst.fst)))

theorem free_rot : Free (rot q) ↔ Free q := by
  simp only [Free,rot]
  exact ⟨fun h => ⟨h.2.2.2,h.1,h.2.1,h.2.2.1⟩,fun h => ⟨h.2.1,h.2.2.1,h.2.2.2,h.1⟩⟩

theorem free_root (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1) (h : q ∈ roots γ β) :
    Free q := by
  obtain ⟨a,b,d,c,u,v,w,r,rfl⟩ := ordered_root D hb h
  refine ⟨D.inj a b u ?_,D.inj b d v ?_,D.inj d c w ?_,(D.inj a c
    (u.trans (v.trans w)) r).symm⟩ <;> linarith only [u,v,w,r]

theorem quad_inside (D : ChartData γ) (h : Free (quad γ s β p)) : Inside p := by
  obtain ⟨ab,bd,dc,ca⟩ := gaps s β p
  refine ⟨fun e => h.1 ?_,fun e => h.2.2.1 ?_,fun e => h.2.1 ?_,fun e => h.2.2.2 ?_⟩
  · rw [e,show ((0:I):ℝ) = 0 from rfl,mul_zero] at ab
    exact congrArg γ (sub_eq_zero.mp ab).symm
  · rw [e,show ((1:I):ℝ) = 1 from rfl,sub_self,mul_zero] at dc
    exact congrArg γ (sub_eq_zero.mp dc).symm
  · rw [e,show ((0:I):ℝ) = 0 from rfl,mul_zero] at bd
    exact congrArg γ (sub_eq_zero.mp bd).symm
  · rw [e,show ((1:I):ℝ) = 1 from rfl,sub_self,mul_zero] at ca
    exact (congrArg γ (sub_eq_zero.mp ca).symm).trans (D.periodic _)

def frame (i : ℕ) (t : I) : ℂ := (-1:ℂ)^i * phase t

theorem frame_ne (i : ℕ) (t : I) : frame i t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Complex.exp_ne_zero _)

theorem frame_cont (i : ℕ) : Continuous (frame i) := by
  unfold frame phase
  fun_prop

theorem frame_end (i : ℕ) : frame i 1 = frame (i+1) 0 := by
  simp only [frame,phase,show ((1:I):ℝ) = 1 from rfl,show ((0:I):ℝ) = 0 from rfl,
    Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,zero_mul,Complex.exp_pi_mul_I,
    Complex.exp_zero,pow_succ]

theorem factors (γ : ℝ → ℂ) (i : ℕ) (β : ℝ) (x : Cube) :
    (sector γ i β x).1 = frame i x.1 * defect (sector γ i β x).2 := by
  induction i generalizing β with
  | zero => simp [sector,frame]
  | succ i ih =>
    simp only [sector,advance,defect_rot,ih,frame,pow_succ]
    ring

theorem sector_data (D : ChartData γ) (i : ℕ) (β : ℝ) (x : Cube) :
    (sector γ i β x).2 ∈ slots γ β ∧ (Free (sector γ i β x).2 → Inside x.2) := by
  induction i generalizing β with
  | zero =>
    exact ⟨⟨_,_,rfl⟩,fun h => RotateBox.interior (t := x.1)
      (quad_inside D (s := (1-β)*x.1/2) (β := β) (p := RotateBox.frame x.1 x.2) h)⟩
  | succ i ih =>
    obtain ⟨⟨s,p,e⟩,inside⟩ := ih (1-β)
    simp only [sector,advance,free_rot]
    refine ⟨?_,inside⟩
    have h := turn_rot D.periodic s (1-β) p
    rw [e,sub_sub_cancel] at h
    exact ⟨_,_,h⟩

def part (γ : ℝ → ℂ) (β : ℝ) (f g : Four → ℂ) (i : ℕ) (x : Cube) : Value :=
  (frame i x.1 * f (sector γ i β x).2,g (sector γ i β x).2)

theorem start (γ : ℝ → ℂ) (β : ℝ) (g : Four → ℂ) :
    part γ β defect g = piece γ β g := by
  funext i x
  exact Prod.ext (factors γ i β x).symm rfl

theorem deform (D : ChartData γ) {F G : I × Four → ℂ} (cf : Continuous F) (cg : Continuous G)
    (ok : ∀ t : I, ∀ q ∈ slots γ β, F (t,q) = 0 → Free q ∧ G (t,q) ≠ 0)
    (h : charged (part γ β (fun q => F (0,q)) (fun q => G (0,q)))) :
    charged (part γ β (fun q => F (1,q)) (fun q => G (1,q))) := by
  let H : ℕ → Hyper → Value :=
    fun i x => part γ β (fun q => F (x.1,q)) (fun q => G (x.1,q)) i x.2
  have ch (i) : Continuous (H i) := by
    have c : Continuous (fun x : Hyper => sector γ i β x.2) :=
      (continuous_sector D.cont i).comp (continuous_const.prodMk continuous_snd)
    have k : Continuous (fun x : Hyper => (x.1,(sector γ i β x.2).2)) :=
      continuous_fst.prodMk c.snd
    exact (((frame_cont i).comp continuous_snd.fst).mul (cf.comp k)).prodMk (cg.comp k)
  have safe' (i) (t : I) : Safe (slice (H i) t) := by
    intro x hx
    change frame i x.1 * F (t,(sector γ i β x).2) = 0 at hx
    obtain ⟨mem,inside⟩ := sector_data D i β x
    have a := ok t _ mem ((mul_eq_zero.mp hx).resolve_left (frame_ne i x.1))
    exact ⟨a.2,inside a.1⟩
  have join (i) : wall (H i) 1 = wall (H (i+1)) 0 := by
    funext x
    simp only [wall,H,part,frame_end,sector_end D]
  have last : H 4 = H 0 := by
    funext x
    simp only [H,part,sector_four,frame]
    norm_num
  exact propagate (H := H) ch safe' join last h

def Ray (q : Four) : Prop := imbalance q = 0 ∧ dot q ≤ 0

theorem ray_closed : IsClosed {q | Ray q} := by
  have ci : Continuous imbalance := by unfold imbalance firstDiag secondDiag; fun_prop
  have cd : Continuous dot := by unfold dot firstDiag secondDiag; fun_prop
  exact (isClosed_eq ci continuous_const).inter (isClosed_le cd continuous_const)

/-- A deformation of the first equation that avoids simultaneous
zeros must still hit the chosen diagonal ray. -/
theorem hit (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (hb : β ∈ Ioo (0:ℝ) 1) {F : I × Four → ℂ} (cf : Continuous F)
    (initial : ∀ q, F (0,q) = defect q)
    (ok : ∀ t : I, ∀ q ∈ slots γ β, F (t,q) = 0 → Free q ∧ shape q ≠ 0) :
    ∃ q ∈ slots γ β, F (1,q) = 0 ∧ Ray q := by
  have l := lt_min hb.1 (sub_pos.mpr hb.2)
  have h : charged (part γ β (fun q => F (0,q)) shape) := by
    rw [show (fun q => F (0,q)) = defect from funext initial,start]
    apply charged_slice D continuous_shape shape_rot l
      ⟨min_le_left _ _,by linarith only [min_le_right β (1-β)]⟩
    rintro p ⟨s,hs,hp⟩ e
    have er : imbalance p = 0 := congrArg Complex.re e
    have ei : 2 * dot p = 0 := congrArg Complex.im e
    exact hn (square_of_joint_zero (genuine_root D (interior_of_band l hs) hp).1
      (by linarith only [ei]) er)
  have k := deform D (G := fun v => shape v.2) cf (continuous_shape.comp continuous_snd) ok h
  let g := fun z : I × Four => GapContinuation.blend (z.1:ℝ) (shape z.2) (-Complex.I)
  have cg : Continuous g := by
    have cs := continuous_shape
    unfold g GapContinuation.blend
    fun_prop
  by_contra! bad
  have good (t : I) (p : Four) (hp : p ∈ slots γ β) (e : F (1,p) = 0) :
      Free p ∧ g (t,p) ≠ 0 := by
    refine ⟨(ok _ _ hp e).1,fun z => ?_⟩
    have eq := GapContinuation.ray_of_zero (v := shape p) (w := -Complex.I)
      t.2 (by simp) z
    have er : imbalance p = 0 := by change (shape p).re = _; rw [eq]; simp
    have ei : 2 * dot p = -‖shape p‖ := by change (shape p).im = _; rw [eq]; simp
    exact bad p hp e ⟨er,by linarith only [ei,norm_nonneg (shape p)]⟩
  have init : (fun p => g (0,p)) = shape := by
    funext p
    simp [g,GapContinuation.blend]
  rw [← init] at k
  have finish := deform (F := fun z => F (1,z.2)) D
    (cf.comp (continuous_const.prodMk continuous_snd)) cg good k
  apply no_constant finish (z := Complex.I)
  intro i x
  simp [part,g,GapContinuation.blend]

end SquarePeg.MovingDefect
end
