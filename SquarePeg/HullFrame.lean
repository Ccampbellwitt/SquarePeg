import SquarePeg.HullChart
import SquarePeg.ChordEighth
import SquarePeg.HullExclusion

/-!
# The two windows of a genuine exterior triangle

All fields refer to the same three parameters on one period-one
curve. In particular the half-turn tests cannot use different
parents, charts or missing points in their endpoint formulas.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {T : Type*} [TopologicalSpace T] {γ : ℝ → ℂ} {k : Chart γ}
  {b c d : T → ℝ} {p : T → ℂ}

structure Frame (k : Chart γ) (b c d : T → ℝ) (p : T → ℂ) : Prop where
  cg : Continuous γ
  per : Function.Periodic γ 1
  inj : ∀ u v, v-u < 1 → InjOn γ (Icc u v)
  cb : Continuous b
  cc : Continuous c
  cd : Continuous d
  cp : Continuous p
  mem : ∀ t, p t ∈ k.ext
  off : ∀ t s, γ s ≠ p t
  ord : ∀ t, b t < c t ∧ c t < d t ∧ d t < b t + 1
  B : ∀ t, γ (b t) = p t + Complex.I * (γ (c t) - p t)
  D : ∀ t, γ (d t) = γ (c t) + Complex.I * (γ (c t) - p t)

namespace Chart
variable (k : Chart γ)

def X (P B C D : ℂ) := k.χ P B - k.χ P D - k.χ C B + k.χ C D

def Y (P B C D : ℂ) := k.χ P D - k.χ P C - k.χ B D + k.χ B C

theorem ends (P : ℂ) (b c d : ℝ) :
    k.angle P (γ c) (γ d) (-1/8) b = k.X P (γ b) (γ c) (γ d) - 1/8 ∧
    k.angle P (γ b) (γ d) (1/8) c = 1/8 - k.Y P (γ b) (γ c) (γ d) := by
  unfold angle access X Y
  constructor <;> ring

theorem base (P Q : ℂ) (d δ : ℝ) : k.angle P Q (γ d) δ d = δ := by
  unfold angle access
  ring

end Chart

private theorem shifted {n : ℤ} (h : n ≠ 0) : 1/2 < |(n:ℝ) - 1/8| := by
  rcases show n ≤ -1 ∨ 1 ≤ n by omega with l|r
  · have m : (n:ℝ) ≤ -1 := by exact_mod_cast l
    linarith [neg_le_abs ((n:ℝ) - 1/8)]
  have m : (1:ℝ) ≤ n := by exact_mod_cast r
  linarith [le_abs_self ((n:ℝ) - 1/8)]

theorem eighth_safe (n : ℤ) : |(n:ℝ) - 1/8| ≠ 1/2 := by
  rcases eq_or_ne n 0 with e|e
  · rw [e,Int.cast_zero,zero_sub,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
    norm_num
  exact (shifted e).ne'

namespace Frame
variable (a : Frame k b c d p)

include a in
theorem sep {u v : ℝ} (uv : u < v) (short : v-u < 1) : γ u ≠ γ v :=
  fun e => uv.ne (a.inj u v short (left_mem_Icc.mpr uv.le) (right_mem_Icc.mpr uv.le) e)

include a in
theorem first (t : T) : |k.angle (p t) (γ (c t)) (γ (d t)) (-1/8) (d t-1)| < 1/2 := by
  have eq : γ (d t-1) = γ (d t) := by simpa using (a.per (d t-1)).symm
  unfold Chart.angle Chart.access
  rw [eq]
  ring_nf
  rw [abs_of_neg (by norm_num : (-1/8:ℝ) < 0)]
  norm_num

theorem last (k : Chart γ) (P B : ℂ) (d : ℝ) :
    |k.angle P B (γ d) (1/8) d| < 1/2 := by
  rw [k.base,abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
  norm_num

variable {x y : ℤ}
def sweep (turn : ∀ t, Turns γ (b t) (c t) (p t))
    (fx : ∀ t, k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
    (gy : ∀ t, k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y) :
    Sweep γ b c d p where
  bc t := (a.ord t).1
  turns := turn
  F := k.band (d := d) (-1/8) a.cg (a.cd.sub continuous_const) a.cb a.cd a.cp
    (a.cg.comp a.cc) a.mem (fun _ => k.boundary _) (fun t => a.off t _)
    (fun t => (a.sep (a.ord t).2.1 (by linarith [(a.ord t).1,(a.ord t).2.2])).symm)
    (fun t => by linarith [(a.ord t).2.2]) (by
      intro t z hz
      exact ⟨a.off _ _,a.sep (hz.2.trans_lt (a.ord t).1) (by linarith [hz.1,(a.ord t).2.1])⟩)
    (fun t => ratio_C (a.off t _) (a.D t)) (fun t => (a.first t).ne) (by
      intro t
      rw [Function.comp_apply,(k.ends _ _ _ _).1,fx t]
      exact eighth_safe _)
  G := k.band (d := d) (1/8) a.cg a.cc a.cd a.cd a.cp
    (a.cg.comp a.cb) a.mem (fun _ => k.boundary _) (fun t => a.off t _)
    (fun t => (a.sep ((a.ord t).1.trans (a.ord t).2.1) (by linarith [(a.ord t).2.2])).symm)
    (fun t => (a.ord t).2.1.le) (by
      intro t z hz
      exact ⟨a.off _ _,(a.sep ((a.ord t).1.trans_le hz.1) (by linarith [hz.2,(a.ord t).2.2])).symm⟩)
    (fun t => ratio_B (a.off t _) (a.B t) (a.D t)) (by
      intro t
      rw [Function.comp_apply,(k.ends _ _ _ _).2,gy t,abs_sub_comm]
      exact eighth_safe _) (fun _ => (last _ _ _ _).ne)
  low := a.first
  high _ := last _ _ _ _

include a in
theorem remote {r : ℝ} {f : ℕ → T} {A : ℝ}
    (cc : Tendsto (c ∘ f) atTop (𝓝 A))
    (cp : Tendsto (p ∘ f) atTop (𝓝 (γ A)))
    (access : Tendsto (fun j => k.access (p (f j)) (γ (c (f j))) (γ (d (f j))) (-1/8))
      atTop (𝓝 r)) (z : ℝ) (hz : z ∈ Ioo (A-1) A) :
    Tendsto (fun j => k.angle (p (f j)) (γ (c (f j))) (γ (d (f j))) (-1/8) z)
      atTop (𝓝 (-r)) := by
  have rh := a.sep hz.2 (by linarith [hz.1])
  have pp := k.at_remote cp (fun _ => a.mem _) (Eventually.of_forall (fun _ => a.off _ _)) rh
  have gc := (a.cg.tendsto A).comp cc
  have ep : ∀ᶠ j in atTop, γ z ≠ (γ ∘ (c ∘ f)) j :=
    (gc.eventually (isOpen_ne.mem_nhds rh.symm)).mono (fun _ e => Ne.symm e)
  have qq := k.at_remote gc (fun _ => k.boundary _) ep rh
  simpa only [sub_self,zero_sub] using (pp.sub qq).sub access

include a in
theorem collapse_P {f : ℕ → T} {A : ℝ}
    (atB : Tendsto (b ∘ f) atTop (𝓝 A))
    (atC : Tendsto (c ∘ f) atTop (𝓝 A))
    (atD : Tendsto (d ∘ f) atTop (𝓝 A)) :
    Tendsto (p ∘ f) atTop (𝓝 (γ A)) := by
  have e : p ∘ f = fun j => γ (b (f j)) + γ (c (f j)) - γ (d (f j)) := by
    funext j
    rw [Function.comp_apply,a.B _,a.D _]
    ring
  rw [e]
  have g := a.cg.tendsto A
  simpa only [add_sub_cancel_right] using ((g.comp atB).add (g.comp atC)).sub (g.comp atD)

include a in
/-- The genuine-triple theorem. A nontrivial relative turn of B to C
about P and zero C-access at a single long D-to-B end exclude simultaneous
nonzero integer readings on the two opposite arcs. -/
theorem one_zero [PreconnectedSpace T] {f : ℕ → T} {A : ℝ}
    (turn : ∀ t, Turns γ (b t) (c t) (p t))
    (fx : ∀ t, k.X (p t) (γ (b t)) (γ (c t)) (γ (d t)) = x)
    (gy : ∀ t, k.Y (p t) (γ (b t)) (γ (c t)) (γ (d t)) = y)
    (atB : Tendsto (b ∘ f) atTop (𝓝 A))
    (atC : Tendsto (c ∘ f) atTop (𝓝 A))
    (atD : Tendsto (d ∘ f) atTop (𝓝 A))
    (access : Tendsto (fun j => k.access (p (f j)) (γ (c (f j))) (γ (d (f j))) (-1/8))
      atTop (𝓝 0)) :
    x = 0 ∨ y = 0 := by
  by_contra! h
  let s := a.sweep turn fx gy
  have collapse : s.Collapse f A :=
    ⟨atB,atC,atD,fun z hz => by
      have v := a.remote atC (a.collapse_P atB atC atD) access z hz
      rw [neg_zero] at v
      exact v⟩
  apply s.exclusion collapse a.cg a.per a.inj
  · intro t
    change 1/2 < |k.angle (p t) (γ (c t)) (γ (d t)) (-1/8) (b t)|
    rw [(k.ends _ _ _ _).1,fx t]
    exact shifted h.1
  intro t
  change 1/2 < |k.angle (p t) (γ (b t)) (γ (d t)) (1/8) (c t)|
  rw [(k.ends _ _ _ _).2,gy t,abs_sub_comm]
  exact shifted h.2

end Frame
end SquarePeg.Hull
