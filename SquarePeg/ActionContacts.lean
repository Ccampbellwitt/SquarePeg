import SquarePeg.ActionScale

/-! # From a polygonal action gap to four marks on the trace -/
noncomputable section
namespace SquarePeg.PegScale
open Set Hollow

variable {S : Set V} {d e r : ℝ} {M : ℝ → ℝ}

theorem turn_dist (a b : V) : dist (quarterTurn a) (quarterTurn b) = dist a b := by
  simp [quarterTurn,Prod.dist_eq,max_comm]

theorem next_side (a b : V) : dist a (hugS1 a b) = dist a b ∧
    dist b (hugS2 a b) = dist a b ∧ dist (hugS1 a b) (hugS2 a b) = dist a b := by
  have h : dist 0 (quarterTurn (b-a)) = dist a b := by
    rw [show (0 : V) = quarterTurn 0 by simp [quarterTurn,← Prod.zero_eq_mk],
      turn_dist,dist_eq_norm,dist_eq_norm]
    simp
  simp only [hugS1,hugS2,dist_add_right]
  exact ⟨by simpa using h,by simpa using h,trivial⟩

theorem diagonal (a b : V) :
    dist a b ≤ dist b (hugS1 a b) ∧ dist a b ≤ dist a (hugS2 a b) := by
  simp only [hugS1,hugS2,quarterTurn,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
    Prod.snd_sub,Prod.dist_eq,Real.dist_eq]
  have via : ∀ (u v : ℝ), (∀ w, v ≤ w → u ≤ w) → u ≤ v := fun _ v f => f v le_rfl
  constructor
  all_goals
    refine via _ _ (fun u h => ?_)
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
    obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
    obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith

def Relative (S : Set V) (r : ℝ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ f ∈ S,
    a ≠ b ∧ a ≠ c ∧ a ≠ f ∧ b ≠ c ∧ b ≠ f ∧ c ≠ f ∧
    dist (hugS1 a b) c < r * dist a b ∧ dist (hugS2 a b) f < r * dist a b

theorem distinct {a b c f : V} (h : 0 < dist a b)
    (hc : dist (hugS1 a b) c < dist a b / 2)
    (hf : dist (hugS2 a b) f < dist a b / 2) :
    a ≠ b ∧ a ≠ c ∧ a ≠ f ∧ b ≠ c ∧ b ≠ f ∧ c ≠ f := by
  obtain ⟨h₁,h₂,h₃⟩ := next_side a b
  obtain ⟨h₄,h₅⟩ := diagonal a b
  refine ⟨dist_pos.mp h,?_,?_,?_,?_,?_⟩
  · rintro rfl
    rw [dist_comm] at hc
    linarith
  · rintro rfl
    rw [dist_comm] at hf
    linarith
  · rintro rfl
    rw [dist_comm] at hc
    linarith
  · rintro rfl
    rw [dist_comm] at hf
    linarith
  · rintro rfl
    linarith [dist_triangle_right (hugS1 a b) (hugS2 a b) c]

theorem Frame.landed (w : Frame S d) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ f ∈ S, w.side ≤ dist a b + 4*d ∧
    dist (hugS1 a b) c ≤ 8*d ∧ dist (hugS2 a b) f ≤ 8*d := by
  obtain ⟨a,ha,hx⟩ := w.x_near
  obtain ⟨b,hb,hy⟩ := w.y_near
  obtain ⟨c,hc,hz⟩ := w.z_near
  obtain ⟨f,hf,ht⟩ := w.t_near
  have hh : w.z = hugS1 w.x w.y ∧ w.t = hugS2 w.x w.y := w.square.balanced_mem
  have hu := dist_sub_sub_le w.y w.x b a
  have hv := dist_add_add_le w.x (quarterTurn (w.y-w.x)) a (quarterTurn (b-a))
  have hw := dist_add_add_le w.y (quarterTurn (w.y-w.x)) b (quarterTurn (b-a))
  rw [turn_dist] at hv hw
  change dist (hugS1 w.x w.y) (hugS1 a b) ≤ _ at hv
  change dist (hugS2 w.x w.y) (hugS2 a b) ≤ _ at hw
  rw [← hh.1] at hv
  rw [← hh.2] at hw
  refine ⟨a,ha,b,hb,c,hc,f,hf,?_,?_,?_⟩
  · unfold Frame.side
    linarith [dist_triangle4 w.x a b w.y,dist_comm b w.y]
  · linarith [dist_triangle_left (hugS1 a b) c w.z]
  · linarith [dist_triangle_left (hugS2 a b) f w.t]


theorem Frame.relative (w : Frame S d) (hd : 0 < d) (hr : 0 < r)
    (h : (20+8/r)*d < w.side) : Relative S r := by
  obtain ⟨a,ha,b,hb,c,hc,f,hf,hs,hs₁,hs₂⟩ := w.landed
  have h₀ : 0 < 8/r*d := by positivity
  have h₁ : 16*d < dist a b := by linarith
  have h₂ : 8*d < r * dist a b := by
    rw [mul_comm r,← div_lt_iff₀ hr, mul_div_right_comm]
    linarith
  obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈⟩ := distinct (by linarith : 0 < dist a b)
    (show dist (hugS1 a b) c < _ by linarith)
    (show dist (hugS2 a b) f < _ by linarith)
  exact ⟨a,ha,b,hb,c,hc,f,hf,h₃,h₄,h₅,h₆,h₇,h₈,hs₁.trans_lt h₂,hs₂.trans_lt h₂⟩

def MeshInput (S : Set V) (e : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ d : ℝ, 0 < d ∧ d < c ∧ Nonempty (Charged S d e M)

theorem relative_of_mesh (hc : IsCompact S) (he : 0 < e)
    (hm : Fades M) (data : MeshInput S e M) (hr : 0 < r) : Relative S r := by
  by_cases h : HasSquare S
  · obtain ⟨x,hx,y,hy,z,hz,t,ht,q⟩ := h
    have h₁ : z = hugS1 x y ∧ t = hugS2 x y := q.balanced_mem
    obtain ⟨rfl,rfl⟩ := h₁
    have hp : 0 < dist x y := dist_pos.mpr q.ne
    have h₀ := mul_pos hr hp
    obtain ⟨h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
      distinct hp (lt_of_eq_of_lt (dist_self _) (half_pos hp))
        (lt_of_eq_of_lt (dist_self _) (half_pos hp))
    exact ⟨x,hx,y,hy,_,hz,_,ht,h₃,h₄,h₅,h₆,h₇,h₈,
      lt_of_eq_of_lt (dist_self _) h₀,lt_of_eq_of_lt (dist_self _) h₀⟩
  obtain ⟨c,hc',H⟩ := mesh_ratio hc h he hm (20+8/r) (by positivity)
  obtain ⟨d,hd,hd',⟨w⟩⟩ := data c hc'
  exact w.relative hd hr (H hd hd' w).1

end SquarePeg.PegScale
