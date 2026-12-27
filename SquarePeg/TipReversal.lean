import SquarePeg.TipRecords

/-!
# Reversing the local rectangle criterion

Reversal exchanges the two long sides and preserves their common
length. The same size threshold therefore works for a connected
family after reflecting its parameter interval.
-/

noncomputable section
namespace SquarePeg.TipReversal
open Set InvariantFour ShortRectangles PhysicalLevel TipPatch

variable {γ : ℝ → ℂ} {t r : ℝ}

private def reflect (q : Four) : Four := ((q.2.2,q.2.1),(q.1.2,q.1.1))

private theorem continuous_reflect : Continuous reflect := by
  unfold reflect
  fun_prop

private theorem reflect_long {q : Four} (h : Long q) : Long (reflect q) := by
  have h₁ : firstDiag (reflect q) = -secondDiag q := neg_sub _ _ |>.symm
  have h₂ : secondDiag (reflect q) = -firstDiag q := neg_sub _ _ |>.symm
  constructor
  · rw [imbalance,h₁,h₂,norm_neg,norm_neg]
    exact sub_eq_zero.mpr (sub_eq_zero.mp h.1).symm
  · have e : dot (reflect q) = dot q := by
      rw [dot,h₁,h₂,Complex.neg_re,Complex.neg_im,Complex.neg_re,Complex.neg_im,dot]
      ring
    exact e.trans_lt h.2

theorem reflect_arc {a b d c : ℝ} (h : OnArc (JordanChart.reverse γ) a b d c) :
    OnArc γ (1-c) (1-d) (1-b) (1-a) := by
  simp only [OnArc, JordanChart.reverse] at h
  obtain ⟨hab,hbd,hdc,hca,hm,hl⟩ := h
  have eq : γ (1-d) + γ (1-a) = γ (1-c) + γ (1-b) :=
    (add_comm _ _).trans (hm.symm.trans (add_comm _ _))
  have hr := reflect_long hl
  simp only [reflect] at hr
  have gap : 1-a < 1-c+1 := by linarith only [hca]
  exact ⟨sub_lt_sub_left hdc 1, sub_lt_sub_left hbd 1, sub_lt_sub_left hab 1, gap, eq, hr⟩

private theorem reflect_rect {q : Four} (h : q ∈ Rects (JordanChart.reverse γ) t r) :
    reflect q ∈ Rects γ (1-t) r ∧ side (reflect q) = side q := by
  obtain ⟨a,b,d,c,ha,hc,harc,rfl⟩ := h
  refine ⟨⟨1-c,1-d,1-b,1-a,by linarith,by linarith,reflect_arc harc,rfl⟩,?_⟩
  have hm := harc.2.2.2.2.1
  simp only [reflect,side]
  congr 1
  linear_combination -hm

theorem reversed_straddles (hs : Straddles γ (1-t) r) :
    Straddles (JordanChart.reverse γ) t r := by
  intro a b d c ha hc harc
  obtain ⟨left,right⟩ := hs _ _ _ _ (by linarith : 1-t-r < 1-c)
    (by linarith : 1-a < 1-t+r) (reflect_arc harc)
  constructor <;> linarith only [left,right]

theorem reversed (h : Stops γ (1-t)) : Stops (JordanChart.reverse γ) t := by
  obtain ⟨r,hr,hr',straddles,barrier⟩ := h
  refine ⟨r,hr,hr',reversed_straddles straddles,?_⟩
  · intro δ hδ
    obtain ⟨ε,hε,bound⟩ := barrier δ hδ
    refine ⟨ε,hε,?_⟩
    rintro S hS conn ⟨p,hp,hδp⟩ q hq
    have sub : reflect '' S ⊆ Rects γ (1-t) r := by
      rintro _ ⟨x,hx,rfl⟩
      exact (reflect_rect (hS hx)).1
    have size : δ ≤ side (reflect p) := by
      rw [(reflect_rect (hS hp)).2]
      exact hδp
    have hq' := bound (reflect '' S) sub (conn.image _ continuous_reflect.continuousOn)
      ⟨_,mem_image_of_mem _ hp,size⟩ _ (mem_image_of_mem _ hq)
    rwa [(reflect_rect (hS hq)).2] at hq'

/-- The two record walls exchange roles under reversal. Negating the
reflected separator restores the required sign at each wall. -/
theorem reversed_records (hs : Straddles γ (1-t) r) (h : TipRecords.Records γ (1-t) r) :
    Straddles (JordanChart.reverse γ) t r ∧ TipRecords.Records (JordanChart.reverse γ) t r := by
  obtain ⟨f,cf,ne,walls⟩ := h
  refine ⟨reversed_straddles hs, fun q => -f (reflect q), (cf.comp continuous_reflect).neg,
    fun q hq => neg_ne_zero.mpr (ne _ (reflect_rect hq).1), ?_⟩
  intro η hη
  obtain ⟨u,⟨hu₁,hu₂⟩,v,⟨hv₁,hv₂⟩,first,last⟩ := walls η hη
  refine ⟨1-v,⟨by linarith only [hv₂],by linarith only [hv₁]⟩,
    1-u,⟨by linarith only [hu₂],by linarith only [hu₁]⟩,?_,?_⟩
  · intro b d c hv hc harc
    have arc := reflect_arc harc
    rw [sub_sub_cancel] at arc
    apply neg_pos.mpr
    simp only [reflect, JordanChart.reverse, sub_sub_cancel]
    exact last (1-c) (1-d) (1-b) (by linarith only [hc]) (by linarith only [hv]) arc
  · intro a b d ha hu harc
    have arc := reflect_arc harc
    rw [sub_sub_cancel] at arc
    apply neg_lt_zero.mpr
    simp only [reflect, JordanChart.reverse, sub_sub_cancel]
    exact first (1-d) (1-b) (1-a) (by linarith only [hu]) (by linarith only [ha]) arc

end SquarePeg.TipReversal
end
