import SquarePeg.HullTail
import SquarePeg.ArcEscape

/-!
# Relative winding puts the entire open missing side behind the arc

An actual arc and its endpoint chord have different turns about P.
Apply the ray test in each direction and move chord hits to endpoints.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Exchange
open scoped unitInterval

variable {γ : ℝ → ℂ} {b c : ℝ} {p : ℂ}

/-- Compare the positively traversed parameter interval with its chord. -/
def arc (γ : ℝ → ℂ) (b c : ℝ) (s : I) := γ ((1-s.val)*b + s.val*c)

structure Turns (γ : ℝ → ℂ) (b c : ℝ) (p : ℂ) : Prop where
  avoid : ∀ t ∈ Icc b c, γ t ≠ p
  chord : ∀ s, mix (γ b) (γ c) s ≠ p
  turn : ArcTurn (arc γ b c) (mix (γ b) (γ c)) p

theorem ray_proj {n : ℂ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (p : ℂ) :
    proj n p < proj n (p + (r:ℂ)*n) := by
  have pos := mul_pos hr (Complex.normSq_pos.mpr hn)
  simp only [Complex.normSq_apply] at pos
  simp [proj,Complex.mul_re,Complex.mul_im]
  linarith

theorem mix_proj (n u v : ℂ) (s : I) :
    proj n (mix u v s) = (1-s.val)*proj n u + s.val*proj n v := by
  simp [proj,mix,Complex.mul_re,Complex.mul_im]
  ring

theorem Turns.behind (a : Turns γ b c p) (h : Continuous γ) (bc : b ≤ c) :
    Behind γ (Icc b c) p := by
  have mem (s : I) : (1-s.val)*b + s.val*c ∈ Icc b c := by
    constructor <;> nlinarith [s.property.1,s.property.2]
  have ca : Continuous (arc γ b c) := by unfold arc; fun_prop
  have cm : Continuous (mix (γ b) (γ c)) := by unfold mix; fun_prop
  intro n hn
  obtain ⟨s,r,hr,hit⟩ := arcTurn_ray ca cm (by simp [arc,mix]) (by simp [arc,mix])
    (fun s => a.avoid _ (mem s)) a.chord a.turn hn
  have e := ray_proj hn hr p
  rcases hit with q|q
  · rw [← q] at e
    exact ⟨_,mem s,e⟩
  rw [← q,mix_proj] at e
  rcases le_total (proj n (γ b)) (proj n (γ c)) with l|l
  · exact ⟨c,⟨bc,le_rfl⟩,by nlinarith [s.property.2]⟩
  exact ⟨b,⟨le_rfl,bc⟩,by nlinarith [s.property.1]⟩

end SquarePeg.Hull
