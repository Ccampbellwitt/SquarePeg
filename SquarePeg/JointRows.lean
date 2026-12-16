import SquarePeg.SixRows

/-!
# Six new contacts over the same marked configurations

Retain two ordered times on each of the three arcs, jointly
on one compact connected set over the given parent family.
Each row keeps its sector choice through the next two lifts.
-/

noncomputable section
namespace SquarePeg.Six
open Set
open scoped unitInterval

abbrev Times := I × I
abbrev Marks (T : Type*) := T × Times × Times × Times

def dx {T : Type*} (z : Marks T) := (z.1,z.2.1)
def xb {T : Type*} (z : Marks T) := (z.1,z.2.2.1)
def bc {T : Type*} (z : Marks T) := (z.1,z.2.2.2)

variable {T : Type*} {A B C : T × I → ℂ}

/-- The order and sector choice of a row pass to any new
parameter space mapping into the old one. -/
private theorem Row.project {Y H : Type*} {U V : ℂ}
    (Z : T × I → ℂ) (f : H → T) {L : Set (H × Times)}
    (row : Row (fun p => Z (f p.1,p.2)) U V L)
    (G : Y → T × Times) (K : Set Y)
    (into : ∀ y ∈ K, ∃ z ∈ L, G y = (f z.1,z.2)) :
    Row Z U V (G '' K) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := into _ hy
    rw [e]
    exact row.1 z hz
  rcases row.2 with short | long
  · left
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := into _ hy
    rw [e]
    exact short z hz
  · right
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,hz,e⟩ := into _ hy
    rw [e]
    exact long z hz

structure Joint (A B C : T × I → ℂ) (S : Set (Marks T)) : Prop where
  first : Row A (1+Complex.I) 0 (dx '' S)
  second : Row B 1 Complex.I (xb '' S)
  third : Row C Complex.I 1 (bc '' S)

variable [MetricSpace T] [CompactSpace T] [ConnectedSpace T]

theorem joint (ca : Continuous A) (cb : Continuous B) (cc : Continuous C)
    {x : T → ℝ} (hx : ∀ t, x t ∈ Ioo 0 1)
    (a₀ : ∀ t, A (t,0) = 1 + Complex.I) (a₁ : ∀ t, A (t,1) = (x t : ℂ))
    (b₀ : ∀ t, B (t,0) = (x t : ℂ)) (b₁ : ∀ t, B (t,1) = Complex.I)
    (c₀ : ∀ t, C (t,0) = Complex.I) (c₁ : ∀ t, C (t,1) = 1)
    (aa : ∀ z, A z ≠ Complex.I ∧ A z ≠ 1)
    (ab : ∀ z, B z ≠ 0 ∧ B z ≠ 1 + Complex.I)
    (ac : ∀ z, C z ≠ 0 ∧ C z ≠ 1 + Complex.I) :
    ∃ S : Set (Marks T), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      Joint A B C S := by
  obtain ⟨K,kk,ck,pk,ka⟩ := rowDX ca hx a₀ a₁ aa
  letI : CompactSpace K := isCompact_iff_compactSpace.mp kk
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp ck
  let f := fun z : K => z.val.1
  have cf : Continuous f := continuous_subtype_val.fst
  obtain ⟨L,kl,cl,pl,lb⟩ := rowXB
    (Z := fun p : K × I => B (f p.1,p.2)) (cb.comp ((cf.comp continuous_fst).prodMk continuous_snd))
    (fun z => hx (f z)) (fun z => b₀ _) (fun z => b₁ _) (fun z => ab _)
  letI : CompactSpace L := isCompact_iff_compactSpace.mp kl
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp cl
  let g := fun z : L => f z.val.1
  have cg : Continuous g := cf.comp continuous_subtype_val.fst
  obtain ⟨M,km,cm,pm,mc⟩ := rowBC
    (Z := fun p : L × I => C (g p.1,p.2)) (cc.comp ((cg.comp continuous_fst).prodMk continuous_snd))
    (fun z => c₀ _) (fun z => c₁ _) (fun z => ac _)
  let F := fun z : L × Times => (g z.1,z.1.val.1.val.2,z.1.val.2,z.2)
  have cF : Continuous F := by unfold F; fun_prop
  refine ⟨F '' M, km.image cF, cm.image _ cF.continuousOn, eq_univ_of_forall ?_, ?_⟩
  · intro t
    obtain ⟨⟨u,i⟩,hu,e⟩ := show t ∈ Prod.fst '' K by rw [pk]; exact mem_univ _
    let v : K := ⟨(u,i),hu⟩
    obtain ⟨⟨w,j⟩,hw,ew⟩ := show v ∈ Prod.fst '' L by rw [pl]; exact mem_univ _
    change w = v at ew
    subst w
    let r : L := ⟨(v,j),hw⟩
    obtain ⟨⟨s,k⟩,hs,es⟩ := show r ∈ Prod.fst '' M by rw [pm]; exact mem_univ _
    change s = r at es
    subst s
    exact ⟨_,⟨_,hs,rfl⟩,e⟩
  constructor
  · apply Row.project A id ka
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,z.1.val.1.property,rfl⟩
  · apply Row.project B f lb
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,z.1.property,rfl⟩
  · apply Row.project C g mc
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hz,rfl⟩

end SquarePeg.Six
