import SquarePeg.DefectSweep
import SquarePeg.JordanChart

/-! An explicit family in coordinates based at the two outside marks.
The fraction distributes the two overhangs. The orientation is fixed
on the whole family. -/

noncomputable section
namespace SquarePeg.DefectSector
open Set ChartBundle InvariantFour BalancedContinuum BalancedCoverage
  MovingDefect RayShort Exchange Trapezoid
open scoped unitInterval

variable {γ : ℝ → ℂ} {β η : ℝ} {q : Four} {S : Set Four}

private theorem quarter (e : shape q = 0) :
    H q = Complex.I * K q ∨ H q = -(Complex.I * K q) := by
  have d : 2 * dot q = 0 := congrArg Complex.im e
  have ort := (geometry q).1.trans (sector_ray e).1
  have eq : ‖K q‖ ^ 2 - ‖H q‖ ^ 2 = 0 := by linarith only [(geometry q).2,d]
  have id (v w : ℂ) : ‖w - Complex.I * v‖ ^ 2 * ‖w + Complex.I * v‖ ^ 2 =
      (‖v‖ ^ 2 - ‖w‖ ^ 2)^2 + 4 * (v.re * w.re + v.im * w.im)^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    ring
  have z := id (K q) (H q)
  rw [eq,ort] at z
  simpa [sq_eq_zero_iff,sub_eq_zero,add_eq_zero_iff_eq_neg] using z

theorem orientation (D : ChartData γ) (hb : 0 < β) (hs : η < 1/4)
    (sub : S ⊆ sectorSet γ β η (-1)) (ns : IsConnected S) :
    (∀ q ∈ S, H q = Complex.I * K q) ∨ (∀ q ∈ S, H q = -(Complex.I * K q)) := by
  let P := {q | H q = Complex.I * K q}
  let N := {q | H q = -(Complex.I * K q)}
  have ch : Continuous H := by unfold H firstDiag secondDiag; fun_prop
  have ck : Continuous K := by unfold K firstDiag secondDiag; fun_prop
  have cp : IsClosed P := isClosed_eq ch (continuous_const.mul ck)
  have cn : IsClosed N := isClosed_eq ch (continuous_const.mul ck).neg
  have cover : S ⊆ P ∪ N := fun _ h => quarter (sub h).2.2.1
  by_contra! bad
  obtain ⟨⟨p,hp,np⟩,⟨n,hn,nn⟩⟩ := bad
  obtain ⟨z,hz,a,b⟩ := isPreconnected_closed_iff.mp ns.isPreconnected _ _ cp cn cover
    ⟨n,hn,(cover hn).resolve_right nn⟩ ⟨p,hp,(cover hp).resolve_left np⟩
  change H z = Complex.I * K z at a
  change H z = -(Complex.I * K z) at b
  have x : Complex.I * K z = 0 := by linear_combination (b-a)/2
  have k := (mul_eq_zero.mp x).resolve_left Complex.I_ne_zero
  have u : firstDiag z = 0 := by
    rw [x] at a
    unfold H at a
    unfold K at k
    linear_combination (a+k)/2
  obtain ⟨s,t,r,y,l,m,w,len,gap,e⟩ := (sub hz).1
  subst z
  have fre := free_of_sector (by norm_num : (-1:ℝ) < 1)
    (outer_ne D hb hs (sub hz).1) (sector_ray (sub hz).2.2.1) (sub hz).2.2.2
  exact D.inj s r ((l.lt_of_ne (fun k => fre.1 (congrArg γ k))).trans_le m)
    (by linarith) (sub_eq_zero.mp u).symm

def Layout (q : Four) (J : ℂ) (j k : ℝ) : Prop :=
  q.1.2 - q.1.1 = (- (j:ℂ) + J*(1+(k:ℂ))) * outer q ∧
  q.2.1 - q.2.2 = ((k:ℂ) + J*(1+(j:ℂ))) * outer q

theorem layout {J : ℂ} {j k : ℝ} (jj : J^2 = -1)
    (rotated : H q = J * K q)
    (eq : defect q = (-((j:ℂ)+k)+J*((k:ℂ)-j))*outer q) :
    Layout q J j k := by
  have krel : K q = 2 * outer q - defect q := by
    unfold K outer defect firstDiag secondDiag
    ring
  rw [krel,eq] at rotated
  have a : 2 * (q.1.2-q.1.1) = H q + defect q := by
    unfold H firstDiag secondDiag defect
    ring
  have b : 2 * (q.2.1-q.2.2) = H q - defect q := by
    unfold H firstDiag secondDiag defect
    ring
  rw [rotated,eq] at a b
  constructor
  · linear_combination a/2 - (((k:ℂ)-j)*outer q/2) * jj
  linear_combination b/2 - (((k:ℂ)-j)*outer q/2) * jj

def Split (q : Four) (J : ℂ) (u : I) :=
  ∃ m > (0:ℝ), Layout q J (m*(1-u.val)) (m*u.val)

def flip (u : I) : I := ⟨1-u.val,sub_nonneg.mpr u.2.2,sub_le_self _ u.2.1⟩

theorem flip_cont : Continuous flip :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem plus_layout {u : I} {m : ℝ} (mp : 0 < m)
    (h : H q = Complex.I * K q)
    (e : defect q = (m:ℂ) * (request (-1) u * outer q)) :
    Split q Complex.I u := by
  refine ⟨m,mp,layout Complex.I_sq h ?_⟩
  rw [e]
  have r : request (-1) u = -1 + Complex.I*(2*(u.val:ℂ)-1) := by
    apply Complex.ext <;> simp [request]
  rw [r]
  push_cast
  ring

theorem minus_layout {u : I} {m : ℝ} (mp : 0 < m)
    (h : H q = -(Complex.I * K q))
    (e : defect q = (m:ℂ) * (request (-1) (flip u) * outer q)) :
    Split q (-Complex.I) u := by
  refine ⟨m,mp,layout (by rw [neg_sq,Complex.I_sq]) (by rw [h,neg_mul]) ?_⟩
  rw [e]
  have r : request (-1) (flip u) = -1 + Complex.I*(2*(1-(u.val:ℂ))-1) := by
    apply Complex.ext <;> simp [request,flip]
  rw [r]
  push_cast
  ring

/-- One compact connected family realizes all continuous prescriptions
for splitting the overhang. At the two extremes, different outside
vertices carry the right angle. -/
theorem templates (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (he : 0 < η) (hs : η < 1/4) :
    ∃ ε > (0:ℝ), ε ≤ 1 ∧ ∀ β ∈ Ioo (0:ℝ) ε,
    ∃ S ⊆ sectorSet γ β η (-1), IsCompact S ∧ IsConnected S ∧
      (∀ q ∈ S, Free q ∧ defect q ≠ 0) ∧
      ∃ J : ℂ, (J = Complex.I ∨ J = -Complex.I) ∧
        ∀ f : Four → I, Continuous f → ∃ q ∈ S, Split q J (f q) := by
  obtain ⟨ε,p,u,sw⟩ := sweep D hn he hs
  refine ⟨ε,p,u,?_⟩
  intro β hb
  obtain ⟨S,sub,ks,ns,good,hit⟩ := sw β hb (-1) (by norm_num)
  refine ⟨S,sub,ks,ns,good,?_⟩
  rcases orientation D hb.1 hs sub ns with pos|neg
  · refine ⟨Complex.I,Or.inl rfl,?_⟩
    intro f cf
    obtain ⟨q,hq,m,mp,e⟩ := hit f cf
    exact ⟨q,hq,plus_layout mp (pos q hq) e⟩
  refine ⟨-Complex.I,Or.inr rfl,?_⟩
  intro f cf
  obtain ⟨q,hq,m,mp,e⟩ := hit (flip ∘ f) (flip_cont.comp cf)
  exact ⟨q,hq,minus_layout mp (neg q hq) e⟩

def Realized (G : Set ℂ) (q : Four) :=
  q.1.1 ∈ G ∧ q.1.2 ∈ G ∧ q.2.1 ∈ G ∧ q.2.2 ∈ G ∧
  Free q ∧ q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ shape q = 0

/-- No conical, regularity or winding hypotheses on the input curve. -/
theorem circle_alternative {Γ : Circle → ℂ} (hc : Continuous Γ) (hi : Function.Injective Γ) :
    HasCenteredSquare (range Γ) ∨
      ∃ S : Set Four, IsCompact S ∧ IsConnected S ∧
        (∀ q ∈ S, Realized (range Γ) q ∧ defect q ≠ 0) ∧
        ∃ J : ℂ, (J = Complex.I ∨ J = -Complex.I) ∧
          ∀ f : Four → I, Continuous f → ∃ q ∈ S, Split q J (f q) := by
  obtain ⟨g,e,⟨D⟩⟩ := JordanChart.chart_on_range hc hi
  rw [← e]
  by_cases h : HasCenteredSquare (range g)
  · exact Or.inl h
  obtain ⟨ε,p,_,sw⟩ := templates D h (η := 1/8) (by norm_num) (by norm_num)
  obtain ⟨β,l,r⟩ := exists_between p
  obtain ⟨S,sub,ks,ns,all,test⟩ := sw β ⟨l,r⟩
  refine Or.inr ⟨S,ks,ns,?_,test⟩
  intro q hq
  obtain ⟨a,b,d,c,u,v,w,len,_,rfl⟩ := (sub hq).1
  have fr := (all _ hq).1
  have ab := u.lt_of_ne (fun x => fr.1 (congrArg g x))
  have dc := w.lt_of_ne (fun x => fr.2.2.1 (congrArg g x))
  exact ⟨⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,fr,
    D.inj a d (ab.trans_le v) (by linarith),D.inj b c (v.trans_lt dc) (by linarith),
    (sub hq).2.2.1⟩,(all _ hq).2⟩

end SquarePeg.DefectSector
end
