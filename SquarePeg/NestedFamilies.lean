import SquarePeg.NestedActive

/-! A single half supports the two bracketing families at every admissible reading. -/
noncomputable section
namespace SquarePeg.Nested
open Set Real SidePasting Transport Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {z d e : ℝ}

open Exchange
variable {A : Reading} {k : Sectors A.γ} {T : Set Triple} {b s : ℝ}

structure Families (a : Sectors γ) (b r c s d e z l u : ℝ) (K L : Set Plane) : Prop where
  central : z ∈ Ioo l u
  interior : Icc l u ⊆ Ioo d (d+1)
  first : Covers Test.F a (d,b) (d,r) l u K
  second : Covers Test.E a (c,d+1) (s,d+1) l u L
  sign : e = 1 ∨ e = -1
  upper : Leaning Test.F K d e
  lower : Leaning Test.E L d e
  edgeF : OnEdge Test.F (d,b) (d,r) d K
  edgeE : OnEdge Test.E (c,d+1) (s,d+1) d L

theorem families (u : UnitPair A k b s d T) (miss : ¬ HasCenteredSquare (range A.γ))
    (w : Only T b A.r A.c s d) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      ∀ z, Qualifies A k b s d z →
      ∃ l v K L, Families k b A.r A.c s d e z l v K L := by
  obtain ⟨f,p,Q,_,y,_,i,j⟩ := common u w
  have h := u.calibrated
  obtain ⟨a,t⟩ := y.parents.both h y.left y.right
  obtain ⟨fG,eG⟩ := genuine y.parents h
  refine ⟨f,p,?_⟩
  rintro z ⟨m,n,x,r⟩
  obtain ⟨l,v,s,g,c,o⟩ := free_gap (probe_cont Test.F h (d,b) (d,A.r))
    (probe_cont Test.E h (A.c,d+1) (s,d+1)) h.cont m
    (fun w => n (.inl w)) (fun w => n (.inr w))
  obtain ⟨K,hK,tK,oK⟩ := cover a i fG p h miss (Ioo_subset_Icc_self s) m c x
  obtain ⟨L,hL,tL,oL⟩ := cover t j eG p h miss (Ioo_subset_Icc_self s) m o r
  exact ⟨l,v,K,L,s,g,hK,hL,p,tK,tL,oK,oL⟩

end SquarePeg.Nested
