import SquarePeg.HullWindow

/-!
# Windows from a single exterior argument

The chart is a real lift in turns on pairs (X,Y), X in the
closed exterior and Y on the curve, X ≠ Y. Normalize both windows
at the genuine point D. There is no compatibility assumption on
additional marked contacts.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Real AlignedIncidence Filter Topology

structure Chart (γ : ℝ → ℂ) where
  ext : Set ℂ
  boundary : ∀ s, γ s ∈ ext
  α : ℂ → Circle
  χ : ℂ → ℂ → ℝ
  cont : ContinuousOn (Function.uncurry χ)
    {u | u.1 ∈ ext ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2}
  lift : ∀ X ∈ ext, ∀ s, X ≠ γ s →
    Circle.exp (2*π*χ X (γ s)) = bearing (γ s-X) / α X

namespace Chart
variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ} (k : Chart γ)

theorem cont_comp {p : T → ℂ} {u : T → ℝ}
    (cg : Continuous γ) (cp : Continuous p) (cu : Continuous u)
    (hp : ∀ t, p t ∈ k.ext) (ne : ∀ t, γ (u t) ≠ p t) :
    Continuous (fun t => k.χ (p t) (γ (u t))) :=
  k.cont.comp_continuous (cp.prodMk (cg.comp cu))
    (fun t => ⟨hp t,mem_range_self _,(ne t).symm⟩)

theorem cont_pair {p : T → ℂ} {l h : T → ℝ}
    (cg : Continuous γ) (cp : Continuous p) (hp : ∀ t, p t ∈ k.ext)
    (ne : ∀ t z, z ∈ Icc (l t) (h t) → γ z ≠ p t) :
    ContinuousOn (fun u : T × ℝ => k.χ (p u.1) (γ u.2))
      {u | u.2 ∈ Icc (l u.1) (h u.1)} :=
  k.cont.comp ((cp.comp continuous_fst).prodMk (cg.comp continuous_snd)).continuousOn
    (fun u hu => ⟨hp u.1,mem_range_self _,(ne u.1 u.2 hu).symm⟩)

/-- At a fixed remote curve point the two readings have the same limit. -/
theorem at_remote {p : ℕ → ℂ} {z a : ℝ}
    (hp : Tendsto p atTop (𝓝 (γ a))) (ext : ∀ j, p j ∈ k.ext)
    (ne : ∀ᶠ j in atTop, γ z ≠ p j) (remote : γ z ≠ γ a) :
    Tendsto (fun j => k.χ (p j) (γ z)) atTop (𝓝 (k.χ (γ a) (γ z))) := by
  have m : (γ a,γ z) ∈ {u : ℂ × ℂ | u.1 ∈ k.ext ∧ u.2 ∈ range γ ∧ u.1 ≠ u.2} :=
    ⟨k.boundary _,mem_range_self _,remote.symm⟩
  exact (k.cont _ m).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hp.prodMk_nhds tendsto_const_nhds,
      ne.mono (fun j hj => ⟨ext j,mem_range_self _,hj.symm⟩)⟩)

def access (P Q D : ℂ) (δ : ℝ) : ℝ := k.χ P D - k.χ Q D - δ

def angle (P Q D : ℂ) (δ z : ℝ) : ℝ :=
  k.χ P (γ z) - k.χ Q (γ z) - k.access P Q D δ

theorem angle_lift {P Q : ℂ} {d δ z : ℝ}
    (hp : P ∈ k.ext) (hq : Q ∈ k.ext)
    (dp : γ d ≠ P) (dq : γ d ≠ Q) (zp : γ z ≠ P) (zq : γ z ≠ Q)
    (ratio : bearing (γ d-P)/bearing (γ d-Q) = Circle.exp (2*π*δ)) :
    Circle.exp (2*π*k.angle P Q (γ d) δ z) = bearing (γ z-P)/bearing (γ z-Q) := by
  apply chord_lift (k.lift _ hp z zp.symm) (k.lift _ hq z zq.symm)
  rw [access,mul_sub,mul_sub,Circle.exp_sub,Circle.exp_sub,
    k.lift _ hp d dp.symm,k.lift _ hq d dq.symm,← ratio]
  rw [div_div_div_comm (bearing (γ d-P)) (k.α P) (bearing (γ d-Q)) (k.α Q),
    div_right_comm,div_self',one_div,inv_div]

def band {l h d : T → ℝ} {p q : T → ℂ} (δ : ℝ)
    (cg : Continuous γ) (cl : Continuous l) (ch : Continuous h) (cd : Continuous d)
    (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ t, p t ∈ k.ext) (hq : ∀ t, q t ∈ k.ext)
    (dp : ∀ t, γ (d t) ≠ p t) (dq : ∀ t, γ (d t) ≠ q t)
    (ord : ∀ t, l t ≤ h t)
    (avoid : ∀ t z, z ∈ Icc (l t) (h t) → γ z ≠ p t ∧ γ z ≠ q t)
    (ratio : ∀ t, bearing (γ (d t)-p t)/bearing (γ (d t)-q t) = Circle.exp (2*π*δ))
    (left : ∀ t, |k.angle (p t) (q t) (γ (d t)) δ (l t)| ≠ 1/2)
    (right : ∀ t, |k.angle (p t) (q t) (γ (d t)) δ (h t)| ≠ 1/2) :
    Window γ l h p q where
  lo := cl
  hi := ch
  ord := ord
  angle t := k.angle (p t) (q t) (γ (d t)) δ
  cont := by
    have a := k.cont_pair (l := l) (h := h) cg cp hp (fun t z hz => (avoid t z hz).1)
    have b := k.cont_pair (l := l) (h := h) cg cq hq (fun t z hz => (avoid t z hz).2)
    have g := ((k.cont_comp cg cp cd hp dp).sub (k.cont_comp cg cq cd hq dq)).sub
      (continuous_const (y := δ))
    exact (a.sub b).sub (g.comp continuous_fst).continuousOn
  avoids := avoid
  lift t z hz := k.angle_lift (hp t) (hq t) (dp t) (dq t)
    (avoid t z hz).1 (avoid t z hz).2 (ratio t)
  left := left
  right := right

end Chart
end SquarePeg.Hull
