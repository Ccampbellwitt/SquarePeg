import SquarePeg.TipPatch
import SquarePeg.ShortRectangleFamily

/-!
# Localizing connected families of short rectangles

Each patch has a middle interval. A short rectangle beginning in
this interval is completely in the patch, hence straddles its center.
In particular it never begins at a wall of the middle interval.
Connectedness traps the entire family in a single patch.
-/

noncomputable section
namespace SquarePeg.TipLocalization
open Set Real Exchange ChartBundle InvariantFour TipPatch
  PhysicalLevel ShortRectangles

variable {γ : ℝ → ℂ} {S : Set Four} {η t r x : ℝ}

def Short (γ : ℝ → ℂ) (η : ℝ) (q : Four) : Prop :=
  ∃ a b d c, OnArc γ a b d c ∧ c-a < η ∧ q = ((γ a,γ b),(γ d,γ c))

theorem relift (D : ChartData γ) {q : Four} (h : Short γ η q) (e : γ x = q.1.1) :
    ∃ b d c, OnArc γ x b d c ∧ c-x < η ∧ q = ((γ x,γ b),(γ d,γ c)) := by
  obtain ⟨a,b,d,c,⟨ab,bd,dc,ca,hm,hl⟩,hs,rfl⟩ := h
  obtain ⟨n,hn⟩ := RhoAlphaConstruction.exists_int_sub_of_apply_eq
    D.cont D.periodic D.inj (show γ a = γ x from e.symm)
  subst x
  refine ⟨b+n,d+n,c+n,⟨by linarith,by linarith,by linarith,by linarith,?_,?_⟩,
    by linarith,?_⟩
  · simpa only [D.periodic_int] using hm
  · simpa only [D.periodic_int] using hl
  · simp only [D.periodic_int]

private theorem locate (D : ChartData γ) (hr : 0 < r) (he : η ≤ r/4)
    (hs : Straddles γ t r) {q : Four} (hq : Short γ η q)
    (hx : x ∈ Icc (t-r/2) (t+r/2)) (e : γ x = q.1.1) :
    x ∈ Ioo (t-r/2) (t+r/2) ∧ q ∈ Rects γ t r := by
  obtain ⟨b,d,c,ha,hc,eq⟩ := relift D hq e
  have left : t-r < x := by linarith only [hx.1,hr]
  have right : c < t+r := by linarith only [hx.2,hc,he,hr]
  obtain ⟨h₁,h₂⟩ := hs _ _ _ _ left right ha
  exact ⟨⟨by linarith only [h₂,hc,he,hr],by linarith only [h₁,hr]⟩,
    x,b,d,c,left,right,ha,eq⟩

/-- A connected vertex projection avoiding two endpoints is trapped
in the arc where it starts. -/
theorem capture_by_vertex (D : ChartData γ) {a b : ℝ} (ks : IsConnected S)
    {f : Four → ℂ} (cf : Continuous f) (onCurve : ∀ p ∈ S, f p ∈ range γ)
    (miss : ∀ p ∈ S, ∀ u ∈ Icc a b, γ u = f p → u ∈ Ioo a b)
    {q : Four} (hq : q ∈ S) (hx : x ∈ Icc a b) (e : γ x = f q) :
    MapsTo f S (γ '' Icc a b) := by
  let U := f ⁻¹' (γ '' Icc a b)
  let V := f ⁻¹' (γ '' Icc b (a+1))
  have cu : IsClosed U := (isCompact_Icc.image D.cont).isClosed.preimage cf
  have cv : IsClosed V := (isCompact_Icc.image D.cont).isClosed.preimage cf
  have cov : S ⊆ U ∪ V := by
    intro p hp
    obtain ⟨u,ep⟩ := onCurve p hp
    let y := a + Int.fract (u-a)
    have ey : γ y = f p := by
      rw [show y = u - (⌊u-a⌋:ℝ) by unfold y Int.fract; ring,
        D.calibrated.int_period,ep]
    rcases le_total y b with hy|hy
    · exact Or.inl ⟨y,⟨le_add_of_nonneg_right (Int.fract_nonneg _),hy⟩,ey⟩
    · exact Or.inr ⟨y,⟨hy,add_le_add_left (Int.fract_lt_one _).le a⟩,ey⟩
  have su : (S ∩ U).Nonempty := ⟨q,hq,x,hx,e⟩
  have sub : S ⊆ U := by
    intro p hp
    by_contra h
    have sv : (S ∩ V).Nonempty := ⟨p,hp,(cov hp).resolve_left h⟩
    obtain ⟨z,hz,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ :=
      isPreconnected_closed_iff.mp ks.isPreconnected U V cu cv cov su sv
    have z₀ := miss z hz u hu eu
    have lb : u < v := z₀.2.trans_le hv.1
    have ub : v < u+1 := hv.2.trans_lt (add_lt_add_right z₀.1 1)
    exact D.inj u v lb ub (eu.trans ev.symm)
  exact fun _ hp => sub hp

/-- Project the first vertex. The two closed arcs cover the whole
curve and overlap only at the excluded walls. -/
theorem capture (D : ChartData γ) (hr : 0 < r) (he : η ≤ r/4)
    (hs : Straddles γ t r) (ks : IsConnected S)
    (short : ∀ q ∈ S, Short γ η q) {q : Four} (hq : q ∈ S)
    (hx : x ∈ Icc (t-r/2) (t+r/2)) (e : γ x = q.1.1) :
    S ⊆ Rects γ t r := by
  have cf : Continuous (fun p : Four => p.1.1) := continuous_fst.comp continuous_fst
  have onCurve : ∀ p ∈ S, p.1.1 ∈ range γ := by
    intro p hp
    obtain ⟨u,v,w,z,_,_,ep⟩ := short p hp
    exact ⟨u,by rw [ep]⟩
  have sub := capture_by_vertex D ks cf onCurve
    (fun p hp _ hu eu => (locate D hr he hs (short p hp) hu eu).1) hq hx e
  intro p hp
  obtain ⟨u,hu,eu⟩ := sub hp
  exact (locate D hr he hs (short p hp) hu eu).2

theorem lower {ι : Type*} (F : Finset ι) (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ ε > (0:ℝ), ∀ i ∈ F, ε ≤ v i := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨ε,hε,h⟩ := ih
    refine ⟨min ε (v a),lt_min hε (hv a),?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h'
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (h i h')

/-- Patches may have unrelated projection axes and unrelated size
barriers. Compactness is used before choosing the large endpoint,
then the finite set of barriers supplies the small endpoint. -/
theorem square (D : ChartData γ) (hn : ¬ HasCenteredSquare (range γ))
    (patches : ∀ t, Stops γ t) : False := by
  classical
  choose r hr hr' hs hbar using patches
  let U := fun t => Ioo (t-r t/4) (t+r t/4)
  have cov : Icc (0:ℝ) 1 ⊆ ⋃ t, U t := by
    intro x _
    exact mem_iUnion.mpr ⟨x,⟨by linarith only [hr x],by linarith only [hr x]⟩⟩
  obtain ⟨F,hF⟩ := isCompact_Icc.elim_finite_subcover U (fun _ => isOpen_Ioo) cov
  obtain ⟨η,hη,limit⟩ := lower F (fun i => r i/4) (fun i => by linarith only [hr i])
  obtain ⟨δ,hδ,span⟩ := ShortRectangleFamily.spanning D hn hη
  choose m hm stop using (fun i => hbar i δ hδ)
  obtain ⟨ε,hε,uniform⟩ := lower F m hm
  obtain ⟨S,_,ks,loc,⟨q,hq,small⟩,big⟩ := span ε hε
  obtain ⟨a,b,d,c,_,_,eq⟩ := loc q hq
  obtain ⟨t,ht⟩ := mem_iUnion.mp
    (hF (show Int.fract a ∈ Icc (0:ℝ) 1 from
      ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩))
  obtain ⟨tF,hx⟩ := mem_iUnion.mp ht
  have e : γ (Int.fract a) = q.1.1 := by rw [Int.fract,D.calibrated.int_period,eq]
  have hx' : Int.fract a ∈ Icc (t-r t/2) (t+r t/2) := by
    change Int.fract a ∈ Ioo (t-r t/4) (t+r t/4) at hx
    constructor <;> linarith only [hr t,hx.1,hx.2]
  have sub := capture D (hr t) (limit t tF) (hs t) ks loc hq hx' e
  exact (not_le.mpr small) ((uniform t tF).trans (stop t S sub ks big q hq))

end SquarePeg.TipLocalization
end
