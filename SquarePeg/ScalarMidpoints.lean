import SquarePeg.ScalarChords

/-! # Simultaneous equality of lengths and a scalar midpoint test -/

noncomputable section
namespace SquarePeg.ScalarChords
open Set Bisector

variable {γ : Circle → ℂ} {a b : Circle} {h : ℂ → ℝ}

theorem complementary (hc : Continuous γ) (hin : Function.Injective γ) (ch : Continuous h)
    (lo : ∀ x ∈ range γ, h (γ a) ≤ h x) (hi : ∀ x ∈ range γ, h x ≤ h (γ b))
    (gap : h (γ a) < h (γ b)) :
    ∃ x y : Edge, Level γ h (h (γ a) + h (γ b)) x ∧ Level γ h (h (γ a) + h (γ b)) y ∧
      len y = len x ∧ vec y = Complex.I * vec x := by
  obtain ⟨K,k,c,_,hit⟩ := cut hc hin ch lo hi gap
  letI : CompactSpace K := isCompact_iff_compactSpace.mp k
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp c
  let s := fun a : K => (⟨a.val.swap,(hit _ a.property).1⟩ : K)
  let v := fun a : K => dir a
  have pos (a : K) : 0 < len a := (hit _ a.property).2.2.2.1
  have hs : Continuous s := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  have inv : Function.Involutive s := fun a => Subtype.ext (Prod.swap_swap _)
  have hv : Continuous v :=
    (vec_cont.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (len_cont.comp continuous_subtype_val))
      (fun a => Complex.ofReal_ne_zero.mpr (pos a).ne')
  have unit (a : K) : ‖v a‖ = 1 := by
    change ‖dir a.val‖ = 1
    rw [dir,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pos a)]
    exact div_self (pos a).ne'
  have odd (a : K) : v (s a) = -v a := by
    change dir a.val.swap = -dir a.val
    rw [dir,dir,vec_swap,len_swap,neg_div]
  let g := fun p : K × K => len p.2 - len p.1
  have cl : Continuous (fun x : K => len x) := len_cont.comp continuous_subtype_val
  have cg : Continuous g := (cl.comp continuous_snd).sub (cl.comp continuous_fst)
  have alt (x y : K) : g (y,s x) = -g (x,y) := by
    change len x.val.swap - len y.val = -(len y.val - len x.val)
    rw [len_swap,neg_sub]
  obtain ⟨x,y,per,e⟩ := Quarter.quarter_zero s hs inv v hv unit odd g cg alt
  have same : len y.val = len x.val := sub_eq_zero.mp e
  refine ⟨x,y,(hit _ x.property).2,(hit _ y.property).2,same,?_⟩
  change vec y.val / (len y.val : ℂ) = Complex.I * (vec x.val / (len x.val : ℂ)) at per
  rw [same,← mul_div_assoc] at per
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (pos x).ne')).mp per

def mid (x : Edge) := (x.1 + x.2) / 2

theorem energy (o : ℂ) (x : Edge) :
    4 * ‖mid x - o‖^2 + len x ^ 2 =
      2 * (‖x.1 - o‖^2 + ‖x.2 - o‖^2) := by
  simp only [len,vec,mid,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.add_re,Complex.add_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

/-- For any prescribed point, two equal perpendicular positive-length
chords have midpoints on the same circle about that point. -/
theorem equidistant (hc : Continuous γ) (hin : Function.Injective γ) (o : ℂ) :
    ∃ x y : Edge, x.1 ∈ range γ ∧ x.2 ∈ range γ ∧ y.1 ∈ range γ ∧ y.2 ∈ range γ ∧
      0 < len x ∧ len y = len x ∧ vec y = Complex.I * vec x ∧ ‖mid x-o‖ = ‖mid y-o‖ := by
  let f := fun z : ℂ => ‖z-o‖^2
  have cf : Continuous f := by unfold f; fun_prop
  have get {h : ℂ → ℝ} (ch : Continuous h) {a b : Circle}
      (lo : ∀ x ∈ range γ, h (γ a) ≤ h x) (hi : ∀ x ∈ range γ, h x ≤ h (γ b))
      (gap : h (γ a) < h (γ b))
      (test : ∀ x y : Edge, Level γ h (h (γ a)+h (γ b)) x →
        Level γ h (h (γ a)+h (γ b)) y → f x.1 + f x.2 = f y.1 + f y.2) :
      ∃ x y : Edge, x.1 ∈ range γ ∧ x.2 ∈ range γ ∧ y.1 ∈ range γ ∧ y.2 ∈ range γ ∧
        0 < len x ∧ len y = len x ∧ vec y = Complex.I * vec x ∧ ‖mid x-o‖ = ‖mid y-o‖ := by
    obtain ⟨x,y,hx,hy,l,p⟩ := complementary hc hin ch lo hi gap
    refine ⟨x,y,hx.1,hx.2.1,hy.1,hy.2.1,hx.2.2.1,l,p,?_⟩
    have eq := test x y hx hy
    unfold f at eq
    have e := energy o y
    rw [l] at e
    have z : ‖mid x-o‖^2 = ‖mid y-o‖^2 := by linarith only [eq,e,energy o x]
    exact le_antisymm (le_of_sq_le_sq z.le (norm_nonneg _))
      (le_of_sq_le_sq z.ge (norm_nonneg _))
  obtain ⟨a,_,lo⟩ := isCompact_univ.exists_isMinOn univ_nonempty (cf.comp hc).continuousOn
  obtain ⟨b,_,hi⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (cf.comp hc).continuousOn
  have m (x) (hx : x ∈ range γ) : f (γ a) ≤ f x := by
    obtain ⟨t,rfl⟩ := hx; exact lo (mem_univ t)
  have n (x) (hx : x ∈ range γ) : f x ≤ f (γ b) := by
    obtain ⟨t,rfl⟩ := hx; exact hi (mem_univ t)
  rcases (m _ (mem_range_self b)).eq_or_lt with e|e
  · have same (x) (hx : x ∈ range γ) : f x = f (γ b) := le_antisymm (n _ hx) (e ▸ m _ hx)
    obtain ⟨u,v,ne,big⟩ := Bisector.diameter hc hin
    let h := fun z : ℂ => ‖z - γ u‖
    have ch : Continuous h := by unfold h; fun_prop
    have ml : ∀ x ∈ range γ, h (γ u) ≤ h x := by intro x _; simp [h]
    have mh : ∀ x ∈ range γ, h x ≤ h (γ v) := by
      rintro _ ⟨t,rfl⟩; exact big u t
    have lt : h (γ u) < h (γ v) := by
      simpa [h] using norm_pos_iff.mpr (sub_ne_zero.mpr (hin.ne ne.symm))
    apply get ch ml mh lt
    intro x y hx hy
    rw [same _ hx.1,same _ hx.2.1,same _ hy.1,same _ hy.2.1]
  · exact get cf m n e (fun _ _ hx hy => hx.2.2.2.trans hy.2.2.2.symm)

end SquarePeg.ScalarChords
end
