import SquarePeg.MaskedFlux
import SquarePeg.PhysicalWinding

/-! Moving signed integer weights defined on the actual complex zero
locus. No extension of the integer label to a half-locus is needed.
This conserves localized angular-grid flux, not by itself Brouwer degree. -/

noncomputable section
namespace SquarePeg.Grid
open Set Filter Finset
open scoped unitInterval Topology Classical

abbrev MovingZero (G : Cube → ℂ) := {x : Cube // G x = 0}

def integerFaceFlux (G : Cube → ℂ) (S : Finset ℤ)
    (h : ℤ → Cube → ℝ) (n : ℕ) (t : I) : ℝ :=
  ∑ k ∈ S, (k : ℝ) * maskedFaceFlux G (h k) n t

private theorem eventually_layers {p : ℕ → ℤ → Prop} (S : Finset ℤ)
    (h : ∀ k ∈ S, ∀ᶠ n : ℕ in atTop, p n k) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ S, p n k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Filter.Eventually.of_forall (by simp)
  | @insert a s ha ih =>
    have h₁ := h a (Finset.mem_insert_self a s)
    have h₂ := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    filter_upwards [h₁,h₂] with n e f
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact e
    exact f k hk

theorem exists_layer_mask {G : Cube → ℂ} (cg : Continuous G)
    {m : MovingZero G → ℤ} (cm : Continuous m) (k : ℤ) :
    ∃ h : Cube → ℝ, Continuous h ∧
      ∀ z : MovingZero G, h z.val = if m z = k then -1 else 1 := by
  haveI : CompactSpace (MovingZero G) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cg continuous_const).isCompact
  let p : MovingZero G → Cube := Subtype.val
  have cp : Continuous p := continuous_subtype_val
  have inj : Function.Injective p := fun _ _ h => Subtype.ext h
  let A := {x : MovingZero G | m x = k}
  have cl : IsClopen A := (isClopen_discrete ({k} : Set ℤ)).preimage cm
  have s : Disjoint (p '' A) (p '' Aᶜ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy ((inj e).symm ▸ hx)
  obtain ⟨u,zero,one,_⟩ := exists_continuous_zero_one_of_isClosed
    (cl.isClosed.isCompact.image cp).isClosed
    (cl.compl.isClosed.isCompact.image cp).isClosed s
  refine ⟨fun x => 2 * u x - 1,
    (continuous_const.mul u.continuous).sub continuous_const,?_⟩
  intro z
  change 2 * u (p z) - 1 = _
  by_cases hz : m z = k
  · rw [if_pos hz,zero (mem_image_of_mem p (show z ∈ A from hz))]
    norm_num
  rw [if_neg hz,one (mem_image_of_mem p (show z ∈ Aᶜ from hz))]
  norm_num

theorem exists_finite_masks {G : Cube → ℂ} (cg : Continuous G)
    {m : MovingZero G → ℤ} (cm : Continuous m) :
    ∃ S : Finset ℤ, 0 ∉ S ∧ (∀ z : MovingZero G, m z ≠ 0 → m z ∈ S) ∧
      ∃ h : ℤ → Cube → ℝ, (∀ k, Continuous (h k)) ∧
        ∀ (k : ℤ) (z : MovingZero G), h k z.val = if m z = k then -1 else 1 := by
  haveI : CompactSpace (MovingZero G) :=
    isCompact_iff_compactSpace.mp (isClosed_eq cg continuous_const).isCompact
  have fin := (isCompact_range cm).finite inferInstance
  let S := fin.toFinset.erase 0
  have nz : 0 ∉ S := Finset.notMem_erase _ _
  have all (z : MovingZero G) (h : m z ≠ 0) : m z ∈ S :=
    Finset.mem_erase.mpr ⟨h,fin.mem_toFinset.mpr (mem_range_self z)⟩
  choose h ch sg using fun k => exists_layer_mask cg cm k
  exact ⟨S,nz,all,h,ch,sg⟩

theorem integer_flux_transport {G : Cube → ℂ} (cg : Continuous G)
    {m : MovingZero G → ℤ} (S : Finset ℤ) (nz : 0 ∉ S)
    (h : ℤ → Cube → ℝ) (ch : ∀ k, Continuous (h k))
    (sign : ∀ (k : ℤ) (z : MovingZero G), h k z.val = if m z = k then -1 else 1)
    (clear : ∀ z : MovingZero G, m z ≠ 0 →
      z.val.2.1 ≠ 0 ∧ z.val.2.1 ≠ 1 ∧ z.val.2.2 ≠ 0 ∧ z.val.2.2 ≠ 1) :
    ∀ᶠ n : ℕ in atTop, integerFaceFlux G S h n 0 = integerFaceFlux G S h n 1 := by
  have flux : ∀ᶠ n : ℕ in atTop, ∀ k ∈ S,
      maskedFaceFlux G (h k) n 0 = maskedFaceFlux G (h k) n 1 := by
    apply eventually_layers S
    intro k hk
    have kn : k ≠ 0 := fun e => nz (e ▸ hk)
    have side (x : Cube) (e : G x = 0) (neg : h k x < 0) :
        x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1 := by
      let z : MovingZero G := ⟨x,e⟩
      have eq : m z = k := by
        by_contra no
        have a := (sign k z).trans (if_neg no)
        change h k x = 1 at a
        linarith
      exact clear z (fun no => kn (eq.symm.trans no))
    have sep (x : Cube) (e : G x = 0) : h k x ≠ 0 := by
      let z : MovingZero G := ⟨x,e⟩
      have a := sign k z
      change h k x = _ at a
      rw [a]
      split <;> norm_num
    exact (selected_masked_cube_flux cg (ch k) side sep).mono fun _ p => p.1
  filter_upwards [flux] with n eq
  unfold integerFaceFlux
  exact Finset.sum_congr rfl fun k hk => by rw [eq k hk]

/-- A slice containing no negative-mask zero has zero selected flux,
even if it contains unselected zeros on its boundary. -/
theorem masked_end_zero {G : Cube → ℂ} {h : Cube → ℝ}
    (cg : Continuous G) (ch : Continuous h) (t : I)
    (safe : ∀ x : I × I, G (t,x)=0 → 0 < h (t,x)) :
    ∀ᶠ n : ℕ in atTop, maskedFaceFlux G h n t = 0 := by
  let F : Cube → ℂ := fun p => G (t,p.2)
  let g : Cube → ℝ := fun p => h (t,p.2) + (p.1:ℝ) * (|h (t,p.2)|+1)
  have cf : Continuous F := cg.comp (continuous_const.prodMk continuous_snd)
  have ck : Continuous g := by unfold g; fun_prop
  have pos (x : Cube) (e : F x=0) : 0<g x := by
    change 0 < h (t,x.2) + (x.1:ℝ)*(|h (t,x.2)|+1)
    exact add_pos_of_pos_of_nonneg (safe x.2 e)
      (mul_nonneg x.1.property.1 (by positivity))
  have top (x : I×I) : ¬ g (1,x) < 0 := by
    have a : (0:ℝ) < h (t,x) + (|h (t,x)|+1) := by linarith [neg_abs_le (h (t,x))]
    have b : g (1,x) = h (t,x)+(|h (t,x)|+1) := by simp [g]
    rw [b]
    exact not_lt.mpr a.le
  filter_upwards [selected_masked_cube_flux cf ck
    (fun x e neg => ((pos x e).asymm neg).elim)
    (fun x e => (pos x e).ne')] with n eq
  have head : maskedFaceFlux F g n 0 = maskedFaceFlux G h n t := by
    simp [maskedFaceFlux,faceCurl,F,g]
  have tail : maskedFaceFlux F g n 1 = 0 := by
    unfold maskedFaceFlux
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro k _
    rw [if_neg (top (node n j,node n k)),zero_mul]
  exact head.symm.trans (eq.1.trans tail)

theorem integer_flux_zero_end {G : Cube → ℂ} (cg : Continuous G)
    {m : MovingZero G → ℤ} (S : Finset ℤ) (nz : 0 ∉ S)
    (h : ℤ → Cube → ℝ) (ch : ∀ k, Continuous (h k))
    (sign : ∀ (k : ℤ) (z : MovingZero G), h k z.val = if m z = k then -1 else 1)
    (t : I) (endzero : ∀ z : MovingZero G, z.val.1=t → m z=0) :
    ∀ᶠ n : ℕ in atTop, integerFaceFlux G S h n t = 0 := by
  have flux : ∀ᶠ n : ℕ in atTop, ∀ k ∈ S, maskedFaceFlux G (h k) n t = 0 := by
    apply eventually_layers S
    intro k hk
    have kn : k ≠ 0 := fun e => nz (e ▸ hk)
    apply masked_end_zero cg (ch k) t
    intro x e
    let z : MovingZero G := ⟨(t,x),e⟩
    have hm := endzero z rfl
    have eq := sign k z
    change h k (t,x)=_ at eq
    rw [hm,if_neg (Ne.symm kn)] at eq
    rw [eq]
    norm_num
  filter_upwards [flux] with n hn
  unfold integerFaceFlux
  apply Finset.sum_eq_zero
  intro k hk
  rw [hn k hk,mul_zero]

end SquarePeg.Grid
end
