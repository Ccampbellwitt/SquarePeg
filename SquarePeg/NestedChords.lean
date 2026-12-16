import SquarePeg.NestedSeparation

/-!
# One family of genuine perpendicular pairs in nested disks

The chord lengths are uniformly positive, the endpoints on different
chords stay separated and one compact connected set realizes a closed
interval of slopes. At zero tilt it includes a centered pair.
-/

noncomputable section
namespace SquarePeg.Bisector
open Set
open scoped unitInterval

/-- Each chord runs between the given arcs. Every member uses four
distinct points, including at the boundary slopes. -/
structure Sweep (P R : I → ℂ) (q b c : ℝ) (W : Set Pair) : Prop where
  compact : IsCompact W
  connected : IsConnected W
  split : ∀ p ∈ W, Split P R p.1 ∧ Split P R p.2
  lengths : ∀ p ∈ W, c ≤ len p.1 ∧ len p.1 ≤ len p.2
  separated : ∀ p ∈ W, ∀ z ∈ Ends p.1, ∀ w ∈ Ends p.2, c / 2 ≤ ‖w-z‖
  perpendicular : ∀ p ∈ W, dir p.2 = Complex.I * dir p.1
  level : ∀ p ∈ W, (total p.1).re - 1 = q * (len p.1 - 1) ∧
    (total p.2).re - 1 = q * (len p.2 - 1)
  nested : ∀ p ∈ W, ‖disp p‖ ≤ delta p
  slopes : ∀ t : ℝ, |t| ≤ b → ∃ p ∈ W, disp p = (⟨q,t⟩ : ℂ) * delta p
  alternative : (∀ p ∈ W, 0 < delta p) ∨ (∀ p ∈ W, delta p = 0 ∧ disp p = 0)

variable {P R : I → ℂ} {q b : ℝ}

/-- This includes either sign of q and the full closed range
of vertical coefficients allowed by the unit disk. -/
theorem Arcs.sweep (h : Arcs P R) (hb : 0 < b) (ball : q^2 + b^2 ≤ 1) :
    ∃ (c : ℝ) (W : Set Pair), 0 < c ∧ Sweep P R q b c W := by
  have hq : |q| < 1 := abs_lt.mpr ⟨by nlinarith,by nlinarith⟩
  obtain ⟨K,hk⟩ := h.cut hq
  obtain ⟨a,ha,small⟩ := hk.1.exists_isMinOn hk.2.1.nonempty len_cont.continuousOn
  obtain ⟨W,kw,cw,sub,good,hit,alt⟩ := hk.slopes hb
  have pos (p) (hp : p ∈ W) : 0 ≤ delta p := by
    rcases alt with yes|yes
    · exact (yes _ hp).le
    · exact (yes _ hp).1.ge
  have nested (p) (hp : p ∈ W) : ‖disp p‖ ≤ delta p :=
    nested_of_slope ball (hk.horizontal (sub hp)) (good _ hp).2 (pos p hp)
  have ep := hk.2.2.2
  refine ⟨len a,W,hk.pos _ ha,⟨kw,cw,?_,?_,?_,fun p hp => (good p hp).1,?_,nested,?_,alt⟩⟩
  · exact fun p hp => ⟨(ep _ (sub hp).1).2.1,(ep _ (sub hp).2).2.1⟩
  · exact fun p hp => ⟨small (sub hp).1,sub_nonneg.mp (pos p hp)⟩
  · intro p hp z hz w hw
    exact (div_le_div_of_nonneg_right (small (sub hp).1) (by norm_num : (0:ℝ) ≤ 2)).trans
      (nested_separation (hk.pos _ (sub hp).1) (hk.pos _ (sub hp).2)
        (good _ hp).1 (nested _ hp) hz hw)
  · exact fun p hp => ⟨(ep _ (sub hp).1).2.2.2,(ep _ (sub hp).2).2.2.2⟩
  · intro t ht
    obtain ⟨p,hp,eq⟩ := hit t ht
    exact ⟨p,hp,Complex.ext (by rw [Complex.re_mul_ofReal]; exact hk.horizontal (sub hp))
      (by rw [Complex.im_mul_ofReal]; exact eq)⟩

/-- For every Jordan embedding choose one diameter for *all* tilts.
The lower bound and the connected family are selected for each tilt. -/
theorem nested_chords {γ : Circle → ℂ} (hc : Continuous γ) (hin : Function.Injective γ) :
    ∃ (O D : ℂ) (P R : I → ℂ), D ≠ 0 ∧ Arcs P R ∧
      (∀ z ∈ range P ∪ range R, O + D*z ∈ range γ) ∧
      ∀ q b : ℝ, 0 < b → q^2 + b^2 ≤ 1 →
        ∃ (c : ℝ) (W : Set Pair), 0 < c ∧ Sweep P R q b c W := by
  obtain ⟨a,b,ne,big⟩ := diameter hc hin
  obtain ⟨P,R,arcs,mem⟩ := diameter_arcs hc hin ne big
  exact ⟨γ a,γ b - γ a,P,R,sub_ne_zero.mpr (hin.ne ne.symm),arcs,mem,
    fun _ _ => arcs.sweep⟩

theorem Split.mem {a} (h : Split P R a) :
    a.1 ∈ range P ∪ range R ∧ a.2 ∈ range P ∪ range R := by
  rcases h with ⟨u,v⟩ | ⟨v,u⟩
  · exact ⟨.inl u,.inr v⟩
  · exact ⟨.inr u,.inl v⟩

end SquarePeg.Bisector
