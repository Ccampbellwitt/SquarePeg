import SquarePeg.PairedDepthsShiftLine
import SquarePeg.PairedDepthsSignedShares

/-! # Using the sign at an earlier stationary point as a compact label -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.ShiftLine
open Set

variable {f g F G : ℝ → ℝ} {L T a s t h y : ℝ} {E : Set DepthTriple}

theorem prior_ne (l : CornerLift (innerVector f g) L) (size : max s t ≤ L)
    (i : NonnegativeInner f g (s,t,h)) (p : Prior f g (s,t,h) y)
    (past : y < min s t) : A f g s t y ≠ 0 := by
  have z := (sum f g s t y).trans p.2.2.1
  intro eq
  exact nonzero l size (i.pos.le.trans p.1) past ⟨eq,by linarith only [eq,z]⟩

def Endpoint (f g : ℝ → ℝ) (E : Set DepthTriple) : Prop :=
  ∃ s t h y, (s,t,h) ∈ E ∧ Prior f g (s,t,h) y ∧
    ((leftShare f g (s,t,h) = 0 ∧ 0 < A f g s t y) ∨
      (leftShare f g (s,t,h) = 1 ∧ A f g s t y < 0))

def Paired (f g : ℝ → ℝ) (E : Set DepthTriple) : Prop :=
  ∃ s t h H u v, (s,t,h) ∈ E ∧ (s,t,H) ∈ E ∧
    Prior f g (s,t,h) u ∧ Prior f g (s,t,H) v ∧
    A f g s t u < 0 ∧ 0 < A f g s t v ∧
    leftShare f g (s,t,H) ≤ leftShare f g (s,t,h)

theorem prior_signs (l : CornerLift (innerVector f g) L)
    (cf : Continuous f) (cg : Continuous g)
    (all : AllShares f g E) (size : ∀ p ∈ E, cutoff p ≤ L)
    (exists_root : ∀ p ∈ E, ∃ y, Prior f g p y)
    (past : ∀ p ∈ E, ∀ y, Prior f g p y → y < min p.1 p.2.1) :
    Endpoint f g E ∨ Paired f g E := by
  let K := {b : DepthTriple × ℝ | b.1 ∈ E ∧ Prior f g b.1 b.2}
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp (all.compact_prior cf cg)
  let z := fun b : K => b.val.1
  let φ := fun b => leftShare f g (z b)
  let u := fun b => outerMarks (z b)
  let a := fun b : K => A f g (z b).1 (z b).2.1 b.val.2
  have cz : Continuous z := continuous_subtype_val.fst
  have cu : Continuous u := cz.fst.prodMk cz.snd.fst
  have cp : Continuous φ := by
    unfold φ leftShare leftChange outerGap
    exact Continuous.div (by fun_prop) (by fun_prop)
      (fun b => (all.positive _ b.property.1).ne')
  have ca : Continuous a := by
    unfold a A innerLeft outerLeft
    fun_prop
  have rng (b : K) := leftShare_range (all.inner _ b.property.1) (all.positive _ b.property.1)
  have nz (b : K) : a b ≠ 0 := prior_ne (h := (z b).2.2) l (size _ b.property.1)
    (all.inner _ b.property.1) b.property.2 (past _ b.property.1 _ b.property.2)
  have hit (θ : ℝ × ℝ → ℝ) (ct : Continuous θ) (rt : ∀ x, θ x ∈ Icc 0 1) :
      ∃ b, φ b = θ (u b) := by
    obtain ⟨p,hp,eq⟩ := all.hit θ ct rt
    obtain ⟨y,o⟩ := exists_root p hp
    exact ⟨⟨(p,y),hp,o⟩,eq⟩
  rcases signed_share_pair cp ca cu rng nz hit with ⟨x,e⟩|⟨x,y,eq,n,p,h⟩
  · exact .inl ⟨_,_,_,_,x.property.1,x.property.2,e⟩
  obtain ⟨⟨⟨s,t,i⟩,r⟩,hx⟩ := x
  obtain ⟨⟨⟨S,U,j⟩,d⟩,hy⟩ := y
  change (s,t) = (S,U) at eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact .inr ⟨s,t,i,j,r,d,hx.1,hy.1,hx.2,hy.2,n,p,h⟩

end SquarePeg.ArcReturn.PairedDepths.ShiftLine
end
