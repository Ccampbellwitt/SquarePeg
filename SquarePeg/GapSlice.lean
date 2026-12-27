import SquarePeg.PreferredShape

/-!
# Compact bands of inscribed parallelograms

The first and third gaps sum to β. Cyclic relabeling replaces β
with 1−β. On a compact band strictly between 0 and 1, even the
lifted diagonal angle can be extended to an alternating continuous
test on the full space of quadruples.
-/

noncomputable section
namespace SquarePeg.GapSlice
open Real Set AlignedIncidence ChartBundle PolygonChart DiagonalMeans Grid
  InvariantFour BalancedContinuum PreferredShape
open scoped unitInterval

variable {γ : ℝ → ℂ} {β s : ℝ} {p : Box} {q : Four}

def quad (γ : ℝ → ℂ) (s β : ℝ) (p : Box) : Four :=
  ((γ (a s β p),γ (b s β p)),(γ (d s β p),γ (c s β p)))

def roots (γ : ℝ → ℂ) (β : ℝ) : Set Four :=
  {q | defect q = 0 ∧ ∃ s p, quad γ s β p = q}

theorem defect_quad (γ : ℝ → ℂ) (s β : ℝ) (p : Box) :
    defect (quad γ s β p) = mismatch γ s β p := rfl

theorem quad_period (D : ChartData γ) (s β : ℝ) (p : Box) (n : ℤ) :
    quad γ (s+n) β p = quad γ s β p := by
  have ea : a (s+n) β p = a s β p + n := by unfold a; ring
  have eb : b (s+n) β p = b s β p + n := by unfold b; ring
  have ed : d (s+n) β p = d s β p + n := by unfold d; ring
  have ec : c (s+n) β p = c s β p + n := by unfold c; ring
  simp only [quad,ea,eb,ed,ec,D.periodic_int]

def turn (p : Box) : Box := (p.2,unitInterval.symm p.1)

theorem turn_rot (hp : Function.Periodic γ 1) (s β : ℝ) (p : Box) :
    quad γ (s+β/2) (1-β) (turn p) = rot (quad γ s β p) := by
  have ea : a (s+β/2) (1-β) (turn p) = b s β p := by
    simp only [turn,a,b,unitInterval.coe_symm_eq]
    ring
  have eb : b (s+β/2) (1-β) (turn p) = d s β p := by
    simp only [turn,b,d,unitInterval.coe_symm_eq]
    ring
  have ed : d (s+β/2) (1-β) (turn p) = c s β p := by
    simp only [turn,d,c,unitInterval.coe_symm_eq]
    ring
  have ec : c (s+β/2) (1-β) (turn p) = a s β p + 1 := by
    simp only [turn,c,a,unitInterval.coe_symm_eq]
    ring
  rw [quad,ea,eb,ed,ec,hp]
  rfl

theorem rotated (D : ChartData γ) (h : q ∈ roots γ β) : rot q ∈ roots γ (1-β) := by
  obtain ⟨hz,s,p,rfl⟩ := h
  exact ⟨by rw [defect_rot,hz,neg_zero],_,_,turn_rot D.periodic s β p⟩

theorem coordinates (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1) (h : q ∈ roots γ β) :
    ∃ a b d c : ℝ, a < b ∧ b < d ∧ d < c ∧ c < a+1 ∧
      q = ((γ a,γ b),(γ d,γ c)) ∧ (b-a)+(c-d) = β := by
  obtain ⟨hz,s,p,rfl⟩ := h
  have z : mismatch γ s β p = 0 := hz
  obtain ⟨u,v,w,r⟩ := ordered hb (zero_inside D hb z) s
  obtain ⟨e,_,f,_⟩ := gaps s β p
  exact ⟨_,_,_,_,u,v,w,r,rfl,by rw [e,f]; ring⟩

theorem ordered_root (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1) (h : q ∈ roots γ β) :
    Ordered γ q := by
  obtain ⟨a,b,d,c,u,v,w,r,e,_⟩ := coordinates D hb h
  exact ⟨a,b,d,c,u,v,w,r,e⟩

theorem genuine_root (D : ChartData γ) (hb : β ∈ Ioo (0:ℝ) 1) (h : q ∈ roots γ β) :
    Genuine (range γ) q ∧ 0 < separation q := by
  have hz := h.1
  obtain ⟨a,b,d,c,u,v,w,r,rfl⟩ := ordered_root D hb h
  simp only [Genuine,separation,lt_min_iff,norm_pos_iff,sub_ne_zero,defect] at *
  refine ⟨⟨mem_range_self _,mem_range_self _,mem_range_self _,mem_range_self _,?_,?_,?_⟩,
    ⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · linear_combination hz
  all_goals apply D.inj <;> linarith only [u,v,w,r]

/-- Include the base point as a coordinate so different spacings
can be compared without choosing any solutions. -/
theorem compact_trace {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (D : ChartData γ) {f : K → ℝ} (cf : Continuous f) :
    IsCompact {z : K × Four | z.2 ∈ roots γ (f z.1)} := by
  let v : K × Cube → K × Four := fun x =>
    (x.1,quad γ x.2.1 (f x.1) x.2.2)
  have cv : Continuous v := by
    have hc := D.cont
    unfold v quad a b c d
    fun_prop
  have e : {z : K × Four | z.2 ∈ roots γ (f z.1)} =
      range v ∩ {z | defect z.2 = 0} := by
    ext z
    constructor
    · rintro ⟨hz,s,p,hp⟩
      let t : I := ⟨Int.fract s,unitInterval.fract_mem s⟩
      refine ⟨⟨(z.1,t,p),Prod.ext rfl ?_⟩,hz⟩
      change quad γ (Int.fract s) (f z.1) p = z.2
      rw [← quad_period D _ _ p ⌊s⌋,Int.fract_add_floor,hp]
    · rintro ⟨⟨x,rfl⟩,h⟩
      exact ⟨h,x.2.1,x.2.2,rfl⟩
  rw [e]
  exact (isCompact_range cv).inter_right
    (isClosed_eq (continuous_defect.comp continuous_snd) continuous_const)

def band (γ : ℝ → ℂ) (l : ℝ) : Set Four :=
  {q | ∃ β ∈ Icc l (1-l), q ∈ roots γ β}

theorem compact_band (D : ChartData γ) (l : ℝ) : IsCompact (band γ l) := by
  have hc := compact_trace (K := Icc l (1-l)) D continuous_subtype_val
  convert hc.image continuous_snd using 1
  ext q
  constructor
  · rintro ⟨β,hb,hq⟩
    exact ⟨(⟨β,hb⟩,q),hq,rfl⟩
  · rintro ⟨⟨⟨β,hb⟩,q⟩,hq,rfl⟩
    exact ⟨β,hb,hq⟩

theorem band_rot (D : ChartData γ) {l : ℝ} (h : q ∈ band γ l) :
    rot q ∈ band γ l := by
  obtain ⟨β,hb,hq⟩ := h
  exact ⟨1-β,⟨by linarith [hb.2],by linarith [hb.1]⟩,rotated D hq⟩

theorem interior_of_band {l : ℝ} (hl : 0 < l) (hb : β ∈ Icc l (1-l)) :
    β ∈ Ioo (0:ℝ) 1 :=
  ⟨hl.trans_le hb.1,hb.2.trans_lt (sub_lt_self _ hl)⟩

theorem band_separation (D : ChartData γ) {l : ℝ} (hl : 0 < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ band γ l, δ ≤ separation q := by
  rcases (band γ l).eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,by simp [h]⟩
  have c : Continuous separation := by unfold separation; fun_prop
  obtain ⟨q,⟨β,hb,hq⟩,hm⟩ := (compact_band D l).exists_isMinOn h c.continuousOn
  exact ⟨separation q,(genuine_root D (interior_of_band hl hb) hq).2,fun _ hx => hm hx⟩

/-- Every continuous alternating test on a rotation-invariant compact
set has a continuous alternating extension to all quadruples. -/
theorem extend {S : Set Four} (cs : IsCompact S) (stable : ∀ q ∈ S, rot q ∈ S)
    {f : Four → ℂ} (cf : ContinuousOn f S) (flip : ∀ q ∈ S, f (rot q) = -f q) :
    ∃ g : Four → ℂ, Continuous g ∧ (∀ q, g (rot q) = -g q) ∧ EqOn g f S := by
  obtain ⟨u,hu⟩ := ContinuousMap.exists_restrict_eq cs.isClosed
    (⟨S.restrict f,continuousOn_iff_continuous_restrict.mp cf⟩ : ContinuousMap S ℂ)
  have eu (q) (hq : q ∈ S) : u q = f q := ContinuousMap.ext_iff.mp hu ⟨q,hq⟩
  let g := fun q => (u q - u (rot q) + u (rot (rot q)) - u (rot (rot (rot q)))) / 4
  refine ⟨g,?_,?_,?_⟩
  · have cu := u.continuous
    have cr := continuous_rot
    unfold g
    fun_prop
  · intro q
    unfold g
    rw [rot_four]
    ring
  · intro q hq
    have h₁ := stable q hq
    have h₂ := stable _ h₁
    have h₃ := stable _ h₂
    unfold g
    rw [eu _ hq,eu _ h₁,eu _ h₂,eu _ h₃,flip _ h₂,flip _ h₁,flip _ hq]
    ring

theorem preferred_extension (D : ChartData γ) {l : ℝ} (hl : 0 < l) :
    ∃ g : Four → ℂ, Continuous g ∧ (∀ q, g (rot q) = -g q) ∧
      EqOn g (preferred D) (band γ l) := by
  have h : band γ l ⊆ {q | Ordered γ q} := by
    rintro q ⟨β,hb,hq⟩
    exact ordered_root D (interior_of_band hl hb) hq
  exact extend (compact_band D l) (fun _ => band_rot D) ((continuous_preferred D).mono h)
    (fun _ hq => preferred_rot D (h hq))

end SquarePeg.GapSlice
end
