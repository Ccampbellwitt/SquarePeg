import Mathlib.Topology.Algebra.Module.Cardinality
import SquarePeg.PinSphere

/-! Equal distances from a continuum of centers to three compact
sets force shared nearest contacts, even at a center with three or
more nearest points. This applies to the limiting pin and its two
rotated copies. -/
noncomputable section
namespace SquarePeg.CommonTangent
open Set Metric MedialContact

variable {S G L M : Set ℂ} {x y : ℂ}

/-- A closed property of a nontrivial continuum which holds away
from a countable set also holds at its exceptional points. -/
theorem extend {E F : Set ℂ} (c : IsPreconnected S) (nt : S.Nontrivial)
    (e : E.Countable) (cl : IsClosed F) (holds : ∀ z ∈ S, z ∉ E → z ∈ F) :
    S ⊆ F := by
  intro a ha
  obtain ⟨b,hb,n⟩ := nt.exists_ne a
  by_contra h
  obtain ⟨r,hr,small⟩ := Metric.isOpen_iff.mp cl.isOpen_compl a h
  have lt := lt_min hr (dist_pos.mpr n)
  obtain ⟨t,out,pos,bnd⟩ :=
    (e.image (fun z => dist z a)).dense_compl ℝ |>.exists_between lt
  have ip := c.intermediate_value ha hb
    (f := fun z => dist z a) (by fun_prop)
  obtain ⟨z,hz,d⟩ := ip (show t ∈ Icc (dist a a) (dist b a) by
    exact ⟨by simpa using pos.le,(lt_min_iff.mp bnd).2.le⟩)
  have ex : z ∉ E := fun q => out ⟨z,q,d⟩
  exact small (mem_ball.mpr (d.trans_lt (lt_min_iff.mp bnd).1)) (holds z hz ex)

/-- An exposed contact belonging to two specified copies. -/
def shared (G L M : Set ℂ) :=
  {a | ∃ p, Near G a p ∧ p ∈ L ∩ M}

theorem closed_shared (k : IsCompact L) (f : IsClosed M) (g : IsClosed G) :
    IsClosed (shared G L M) := by
  let s := L ∩ M
  haveI : CompactSpace s := isCompact_iff_compactSpace.mp (k.inter_right f)
  let D := {w : ℂ × s | Near G w.1 w.2.val}
  have eq : D = {w : ℂ × s | w.2.val ∈ G} ∩ ⋂ q ∈ G,
      {w : ℂ × s | ‖w.2.val-w.1‖ ≤ ‖q-w.1‖} := by
    ext x
    simp only [D,Near,mem_setOf_eq,mem_inter_iff,mem_iInter]
  have cl : IsClosed D := by
    rw [eq]
    refine IsClosed.inter (g.preimage (continuous_subtype_val.comp continuous_snd)) ?_
    apply isClosed_iInter
    intro q
    apply isClosed_iInter
    intro _
    exact isClosed_le (by fun_prop) (by fun_prop)
  have pr : shared G L M = Prod.fst '' D := by
    ext z
    constructor
    · rintro ⟨p,np,j⟩
      exact ⟨(z,⟨p,j⟩),np,rfl⟩
    rintro ⟨⟨z,p⟩,np,rfl⟩
    exact ⟨p,np,p.property⟩
  rw [pr]
  exact isClosedMap_fst_of_compactSpace D cl

/-- Each copy realizes the common distance to the union. We may
use the three boundaries as the compact sets. -/
def touches (G L M : Set ℂ) (a : ℂ) : Prop :=
  let K := G ∪ L ∪ M
  (∃ p ∈ G, Near K a p) ∧ (∃ p ∈ L, Near K a p) ∧ (∃ p ∈ M, Near K a p)

theorem every_center (c : IsPreconnected S) (nt : S.Nontrivial)
    (g : IsCompact G) (l : IsCompact L) (m : IsCompact M)
    (hits : ∀ a ∈ S, touches G L M a) :
    let K := G ∪ L ∪ M
    S ⊆ shared K G L ∪ shared K G M ∪ shared K L M := by
  let K := G ∪ L ∪ M
  have k : IsClosed K := ((g.union l).union m).isClosed
  refine extend c nt (countable_triple K)
    (((closed_shared g l.isClosed k).union (closed_shared g m.isClosed k)).union
      (closed_shared l m.isClosed k)) ?_
  intro a ha ordinary
  obtain ⟨⟨p,hp,np⟩,⟨q,hq,nq⟩,⟨z,hz,nz⟩⟩ := hits a ha
  by_cases e : p = q
  · exact Or.inl (Or.inl ⟨p,np,hp,e.symm ▸ hq⟩)
  by_cases h : p = z
  · exact Or.inl (Or.inr ⟨p,np,hp,h.symm ▸ hz⟩)
  by_cases j : q = z
  · exact Or.inr ⟨q,nq,hq,j.symm ▸ hz⟩
  exact False.elim (ordinary ⟨p,q,z,np,nq,nz,e,h,j⟩)

open AcutePin PinSphere CenterRays
open Complex (I)

variable {B A P H : ℂ} {ρ : ℂ → ℝ} {u t : ℝ}

def copies (B : ℂ) (G : Set ℂ) :=
  G ∪ dia B ⁻¹' G ∪ adj B ⁻¹' G

theorem compact_preimages (B : ℂ) (g : IsCompact G) :
    IsCompact (dia B ⁻¹' G) ∧ IsCompact (adj B ⁻¹' G) := by
  have j : dia B ⁻¹' G = AcutePin.midpoint B '' G := by
    ext p
    constructor
    · exact fun m => ⟨dia B p,m,midpoint_dia _ _⟩
    rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,dia_midpoint]
  have q : adj B ⁻¹' G = fromC B '' G := by
    ext p
    constructor
    · intro m
      refine ⟨adj B p,m,?_⟩
      unfold fromC adj
      linear_combination -(p-B)*Complex.I_sq
    rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,(fromC_identity _ _).1]
  rw [j,q]
  exact ⟨g.image (by unfold AcutePin.midpoint; fun_prop),
    g.image (by unfold fromC; fun_prop)⟩

theorem similarities (B P A : ℂ) :
    ‖dia B P-dia B A‖ = k*‖P-A‖ ∧ ‖adj B P-adj B A‖ = ‖P-A‖ := by
  have q : ‖1-I‖ = k := by
    have eq : ‖1-I‖^2 = 2 := by norm_num [Complex.sq_norm,Complex.normSq_apply]
    nlinarith [kk,k_pos,norm_nonneg (1-I)]
  have d : dia B P-dia B A = (1-I)*(P-A) := by unfold dia; ring
  have e : adj B P-adj B A = -I*(P-A) := by unfold adj; ring
  simp only [d,e,norm_mul,q,norm_neg,Complex.norm_I,one_mul,and_self]

structure Equal (ρ : ℂ → ℝ) (B A : ℂ) (u : ℝ) : Prop where
  a : ρ A = -u
  d : ρ (dia B A) = -k*u
  c : ρ (adj B A) = -u

theorem hit_eq {r : ℝ} (h : Hit ρ B A r (1/3) (1/3) (1/3)) :
    Equal ρ B A (r/3) := by
  constructor
  · rw [h.pa]; ring
  · rw [h.pd]; ring
  rw [h.pc]; ring

theorem half_side (eq : Equal ρ B A u) (hu : 0 ≤ u)
    (h : 0 < ρ H) (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (ht : t ∈ Icc (0:ℝ) 1) (hit : H = ChordSweep.center B A 1 t) :
    2*u < ‖A-B‖ := by
  have bound := ChordSweep.offset ρ lip ht hit
  rw [eq.a,eq.d] at bound
  nlinarith [one_lt]

theorem values (eq : Equal ρ B A u) (lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖)
    (P : ℂ) :
    ρ P + u ≤ ‖P-A‖ ∧ ρ (dia B P) + k*u ≤ k*‖P-A‖ ∧
      ρ (adj B P) + u ≤ ‖P-A‖ := by
  have a := lip P A
  have d := lip (dia B P) (dia B A)
  have c := lip (adj B P) (adj B A)
  rw [eq.a,norm_sub_rev] at a
  rw [eq.d,norm_sub_rev,(similarities _ _ _).1] at d
  rw [eq.c,norm_sub_rev,(similarities _ _ _).2] at c
  exact ⟨by linarith only [a],by linarith only [d],by linarith only [c]⟩

structure Boundary (ρ : ℂ → ℝ) (G : Set ℂ) : Prop where
  zero : ∀ z, ρ z = 0 ↔ z ∈ G
  lip : ∀ x y, ρ x - ρ y ≤ ‖y-x‖
  attained : ∀ z, ρ z ≤ 0 → ∃ p ∈ G, ‖p-z‖ = -ρ z

theorem lower (bd : Boundary ρ G) (eq : Equal ρ B A u)
    (p : P ∈ copies B G) : u ≤ ‖P-A‖ := by
  obtain ⟨a,d,c⟩ := values eq bd.lip P
  rcases p with (h|h)|h
  · linarith only [a,(bd.zero _).mpr h]
  · have hz : ρ (dia B P) = 0 := (bd.zero _).mpr h
    apply le_of_mul_le_mul_left _ k_pos
    linarith only [d,hz]
  have hz : ρ (adj B P) = 0 := (bd.zero _).mpr h
  linarith only [c,hz]

theorem simultaneous (bd : Boundary ρ G) (eq : Equal ρ B A u) (hu : 0 ≤ u) :
    touches G (dia B ⁻¹' G) (adj B ⁻¹' G) A ∧
      ∀ p, Near (copies B G) A p → ‖p-A‖ = u := by
  obtain ⟨p,hp,dp⟩ := bd.attained A (by rw [eq.a]; linarith)
  obtain ⟨q,hq,dq⟩ := bd.attained (dia B A)
    (by rw [eq.d]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr k_pos.le) hu)
  obtain ⟨z,hz,dz⟩ := bd.attained (adj B A) (by rw [eq.c]; linarith)
  rw [eq.a,neg_neg] at dp
  rw [eq.d,neg_mul,neg_neg] at dq
  rw [eq.c,neg_neg] at dz
  have near (x : ℂ) (hx : x ∈ copies B G) (dx : ‖x-A‖ = u) :
      Near (copies B G) A x :=
    ⟨hx,fun _ h => dx.trans_le (lower bd eq h)⟩
  have mp : p ∈ copies B G := Or.inl (Or.inl hp)
  refine ⟨⟨⟨p,hp,near p mp dp⟩,?_,?_⟩,?_⟩
  · have mq : AcutePin.midpoint B q ∈ dia B ⁻¹' G := by rwa [mem_preimage,dia_midpoint]
    refine ⟨_,mq,near _ (Or.inl (Or.inr mq)) ?_⟩
    apply mul_left_cancel₀ k_pos.ne'
    rw [← (similarities B _ _).1,dia_midpoint,dq]
  · have mz : fromC B z ∈ adj B ⁻¹' G := by rwa [mem_preimage,(fromC_identity _ _).1]
    refine ⟨_,mz,near _ (Or.inr mz) ?_⟩
    rw [← (similarities B _ _).2,(fromC_identity _ _).1,dz]
  intro x h
  exact le_antisymm ((h.2 p mp).trans_eq dp) (lower bd eq h.1)

/-- A shared contact at P gives a genuine triangle with strictly
exterior missing vertex. The identity of that vertex can vary. -/
def Exterior (ρ : ℂ → ℝ) (G : Set ℂ) (B P : ℂ) : Prop :=
  (P ∈ G ∧ dia B P ∈ G ∧ ρ (adj B P) < 0) ∨
  (P ∈ G ∧ adj B P ∈ G ∧ ρ (dia B P) < 0) ∨
  (dia B P ∈ G ∧ adj B P ∈ G ∧ ρ P < 0)

theorem forced (bd : Boundary ρ G) (g : IsCompact G)
    (hb : B ∈ G) (miss : ¬ Exchange.HasCenteredSquare G)
    (c : IsPreconnected S) (nt : S.Nontrivial) {d : ℂ → ℝ}
    (eq : ∀ x ∈ S, Equal ρ B x (d x)) (pos : ∀ x ∈ S, 0 ≤ d x)
    (h : A ∈ S) (small : 2*d A < ‖A-B‖) :
    ∃ p, Near (copies B G) A p ∧ ‖p-A‖ = d A ∧
      ‖A-B‖ < 2*‖p-B‖ ∧ 2*‖p-B‖ < 3*‖A-B‖ ∧ Exterior ρ G B p := by
  obtain ⟨l,m⟩ := compact_preimages B g
  have hits (x) (hx : x ∈ S) := simultaneous bd (eq x hx) (pos x hx)
  have p := every_center c nt g l m (fun x hx => (hits x hx).1) h
  have pair : ∃ p, Near (copies B G) A p ∧
      ((p ∈ G ∧ dia B p ∈ G) ∨ (p ∈ G ∧ adj B p ∈ G) ∨
        (dia B p ∈ G ∧ adj B p ∈ G)) := by
    rcases p with (⟨p,j,e⟩|⟨p,j,e⟩)|⟨p,j,e⟩
    · exact ⟨p,j,Or.inl e⟩
    · exact ⟨p,j,Or.inr (Or.inl e)⟩
    exact ⟨p,j,Or.inr (Or.inr e)⟩
  obtain ⟨P,n,j⟩ := pair
  have r := (hits _ h).2 _ n
  have lo : ‖A-B‖ < 2*‖P-B‖ := by
    have f := norm_sub_le_norm_sub_add_norm_sub A P B
    rw [norm_sub_rev A P] at f
    linarith
  have hi : 2*‖P-B‖ < 3*‖A-B‖ := by
    linarith [norm_sub_le_norm_sub_add_norm_sub P A B]
  have ne : P ≠ B := by
    rintro rfl
    rw [sub_self,norm_zero] at lo
    linarith [norm_nonneg (A-P)]
  refine ⟨P,n,r,lo,hi,?_⟩
  obtain ⟨a,b,w⟩ := values (eq A h) bd.lip P
  rw [r] at a b w
  rcases j with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact Or.inl ⟨p,q,lt_of_le_of_ne (by linarith)
      (fun e => miss (square hb p q ((bd.zero _).mp e) ne))⟩
  · exact Or.inr (Or.inl ⟨p,q,lt_of_le_of_ne (by linarith)
      (fun e => miss (square hb p ((bd.zero _).mp e) q ne))⟩)
  exact Or.inr (Or.inr ⟨p,q,lt_of_le_of_ne (by linarith)
    (fun e => miss (square hb ((bd.zero _).mp e) p q ne))⟩)

end SquarePeg.CommonTangent
end
