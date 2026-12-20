import SquarePeg.TransportDisk
import SquarePeg.JumpDisk

/-!
# From a count to a compact family in the real open strip

Each bottom zero carries one of two readings. The return needs
only a preconnected set on which the scalar has strict sign.
-/
noncomputable section
namespace SquarePeg.Transport
open Set SidePasting LocalDegree
open scoped unitInterval

def Charged (r : I → ℝ) (L U : I → Prop) : Prop :=
  ∃ P : Potential r, P.index 0 1 ≠ 0 ∧
    ∀ z : Zeros r, (P.jump z = 1 ∧ L z) ∨ (P.jump z = 0 ∧ U z)

variable {R : Disk → ℝ} {L U : I → Prop}

theorem linked (c : Continuous R)
    (sides : ∀ u, ∀ x ∈ ({0,1} : Set I), R (u,x) ≠ 0)
    (top : ∀ x, R (1,x) ≠ 0) (count : Charged (R ∘ edge) L U) :
    ∃ K : Set Disk, IsCompact K ∧ IsConnected K ∧
      (∀ v ∈ K, R v = 0) ∧
      (∃ x, edge x ∈ K ∧ L x) ∧ (∃ x, edge x ∈ K ∧ U x) := by
  obtain ⟨P,n,j⟩ := count
  obtain ⟨x,y,ex,ey,t,ne⟩ := varies c sides top P n
  haveI : CompactSpace (Zeros R) :=
    isCompact_iff_compactSpace.mp (isClosed_eq c continuous_const).isCompact
  let K := Subtype.val '' connectedComponent x
  refine ⟨K,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  have b (z : Zeros R) (h : z ∈ connectedComponent x) (e : z.val.1 = 0) :
      edge z.val.2 ∈ K ∧
      ((P.neg z.val.2 - P.pos z.val.2 = 1 ∧ L z.val.2) ∨
       (P.neg z.val.2 - P.pos z.val.2 = 0 ∧ U z.val.2)) := by
    have eq : z.val = edge z.val.2 := Prod.ext e rfl
    exact ⟨⟨z,h,eq⟩,j ⟨z.val.2,show R (edge z.val.2) = 0 by rw [← eq,z.property]⟩⟩
  obtain ⟨hx,ax⟩ := b x mem_connectedComponent ex
  obtain ⟨hy,ay⟩ := b y t ey
  rcases ax with ⟨a,m⟩|⟨a,m⟩ <;> rcases ay with ⟨d,u⟩|⟨d,u⟩
  · exact False.elim (ne (a.trans d.symm))
  · exact ⟨⟨_,hx,m⟩,⟨_,hy,u⟩⟩
  · exact ⟨⟨_,hy,u⟩,⟨_,hx,m⟩⟩
  exact False.elim (ne (a.trans d.symm))

theorem carry {p q : Plane} {S : Set Plane} {r : Plane → ℝ}
    (c : Continuous r) (conn : IsPreconnected S) (sub : S ⊆ band 1)
    (neg : ∀ x ∈ S, r x < 0) (hp : p ∈ S) (hq : q ∈ S)
    (count : Charged (r ∘ Path.segment p q) L U) :
    ∃ K : Set Plane, IsCompact K ∧ IsConnected K ∧ K ⊆ band 1 ∧
      (∀ v ∈ K, r v = 0) ∧
      (∃ x, Path.segment p q x ∈ K ∧ L x) ∧
      (∃ x, Path.segment p q x ∈ K ∧ U x) := by
  obtain ⟨H,ch,m,b,s,t⟩ := disk c conn sub neg hp hq
  have e : (r ∘ H) ∘ edge = r ∘ Path.segment p q := funext fun x => congrArg r (b x)
  rw [← e] at count
  obtain ⟨K,k,d,z,⟨x,hx,l⟩,⟨y,hy,u⟩⟩ := linked (c.comp ch)
    (fun i j a => (s i j a).ne) (fun i => (t i).ne) count
  refine ⟨H '' K,k.image ch,d.image _ ch.continuousOn,?_,?_,
    ⟨x,⟨_,hx,b x⟩,l⟩,⟨y,⟨_,hy,b y⟩,u⟩⟩
  · rintro _ ⟨v,_,rfl⟩
    exact m v
  rintro _ ⟨v,hv,rfl⟩
  exact z v hv

end SquarePeg.Transport
