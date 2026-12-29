import SquarePeg.VertexStrip

/-!
# Successive vertical contacts in a triangle

Write a boundary point as (x, -s). At each mark of the arm through the
apex, a partner on the opposite arm gives two strict interior predictions.
The upper vertical contact of the first prediction is the next mark,
provided it is still above the opposite arm. There is no continuity
assumption on the choice of partner. The count n excludes the apex step.
-/

noncomputable section
namespace SquarePeg.Quadrant
open Support

section RealCoordinates

variable {ι : Type*} {J K : ι → Prop} {x s : ι → ℝ} {o : ι} {a b h r : ℝ}

/-- A partner j on the opposite arm and a vertical contact k above the
first prediction. The last inequality uses the base support at the
second prediction. -/
def ContactStep (J K : ι → Prop) (x s : ι → ℝ) (h : ℝ) : Prop :=
  ∀ i, K i → ∃ j, J j ∧ ∃ k,
    x k = x i + s j - s i ∧ s k < s i + (x i - x j) ∧ x i - x j < h - s j

/-- The initial excursion bound a is only needed to the left of the
apex. The later bound b is needed only where x + (h - s) exceeds h - a.
The witness is a boundary contact, which may be on either arm at the
last step. -/
theorem successive_contact_witness
    (step : ContactStep J K x s h) (apex : K o) (xo : x o = 0) (so : s o = 0)
    (top : ∀ i, 0 ≤ s i) (cover : ∀ i, s i < h → J i ∨ K i)
    (left : ∀ i, J i → x i ≤ 0 → h - s i ≤ a)
    (tail : ∀ i, J i → h - a < x i + (h - s i) → h - s i ≤ b)
    (bn : 0 ≤ b) (n : ℕ) (room : (n : ℝ) * b ≤ h - a) :
    ∃ k, h - a ≤ x k ∧
      ((n : ℝ) + 1) * (h - a) - n * ((n : ℝ) + 1) / 2 * b ≤ x k ∧
      s k < a + n * b := by
  induction n with
  | zero =>
    obtain ⟨j,hj,k,ex,es,base⟩ := step o apex
    have neg : x j ≤ 0 := by linarith [top k]
    have dj := left j hj neg
    refine ⟨k,?_,?_,?_⟩ <;> push_cast <;> linarith
  | succ n ih =>
    rw [Nat.cast_succ] at room
    obtain ⟨i,xi,progress,si⟩ := ih (by linarith)
    have gap : b < h - s i := by linarith
    have ki : K i := by
      rcases cover i (by linarith) with ji|ki
      · exact (not_le.mpr gap (tail i ji (by linarith))).elim
      · exact ki
    obtain ⟨j,hj,k,ex,es,base⟩ := step i ki
    have dj := tail j hj (by linarith)
    refine ⟨k,?_,?_,?_⟩ <;> push_cast <;> linarith

/-- The side support bounds the horizontal distance travelled after
the apex step and n further returns. -/
theorem successive_contact_bound
    (step : ContactStep J K x s h) (apex : K o) (xo : x o = 0) (so : s o = 0)
    (top : ∀ i, 0 ≤ s i) (cover : ∀ i, s i < h → J i ∨ K i)
    (left : ∀ i, J i → x i ≤ 0 → h - s i ≤ a)
    (tail : ∀ i, J i → h - a < x i + (h - s i) → h - s i ≤ b)
    (bn : 0 ≤ b) (hp : 0 < h) (rp : 0 < r) (side : ∀ i, h * x i ≤ r * s i)
    (n : ℕ) (room : (n : ℝ) * b ≤ h - a) :
    h * (((n : ℝ) + 1) * (h - a) - n * ((n : ℝ) + 1) / 2 * b) < r * (a + n * b) := by
  obtain ⟨k,_,ex,es⟩ :=
    successive_contact_witness step apex xo so top cover left tail bn n room
  exact ((mul_le_mul_of_nonneg_left ex hp.le).trans (side k)).trans_lt
    (mul_lt_mul_of_pos_left es rp)

/-- When the left excursion is at most half the height, the entire
tail condition follows from an excursion bound on the right half. -/
theorem contact_tail_of_halves
    (half : 2 * a ≤ h) (left : ∀ i, J i → x i ≤ 0 → h - s i ≤ a)
    (right : ∀ i, J i → 0 ≤ x i → h - s i ≤ b) :
    ∀ i, J i → h - a < x i + (h - s i) → h - s i ≤ b := by
  intro i ji hi
  apply right i ji
  by_contra! neg
  linarith [left i ji neg.le]

/-- A necessary width inequality independent of the return count.
In particular a zero excursion on the later half is impossible. -/
theorem successive_contact_width (hp : 0 < h) (rp : 0 < r) (ah : a < h)
    (bn : 0 ≤ b)
    (bounds : ∀ n : ℕ, (n : ℝ) * b ≤ h - a →
      h * (((n : ℝ) + 1) * (h - a) - n * ((n : ℝ) + 1) / 2 * b) < r * (a + n * b)) :
    (h - a)^2 < b * (2 * r - (h - a)) := by
  have width (n : ℕ) (room : (n : ℝ) * b ≤ h - a) :
      ((n : ℝ) + 1) * (h - a) - n * ((n : ℝ) + 1) / 2 * b < r := by
    apply lt_of_mul_lt_mul_left _ hp.le
    rw [mul_comm h r]
    exact (bounds n room).trans_le (mul_le_mul_of_nonneg_left (by linarith) rp.le)
  have tp : 0 < h - a := sub_pos.mpr ah
  rcases bn.eq_or_lt with e|bp
  · subst b
    obtain ⟨n,hn⟩ := exists_nat_gt (r / (h - a))
    have high := (div_lt_iff₀ tp).mp hn
    have low := width n (by simpa using tp.le)
    linarith
  · let n := ⌊(h - a) / b⌋₊
    have lo : (n : ℝ) * b ≤ h - a :=
      (le_div_iff₀ bp).mp (Nat.floor_le (div_nonneg tp.le bp.le))
    have hi : h - a < ((n : ℝ) + 1) * b :=
      (div_lt_iff₀ bp).mp (Nat.lt_floor_add_one _)
    have rem := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)
    linarith only [rem, mul_lt_mul_of_pos_left (width n lo) bp]

end RealCoordinates

section Curve

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {J K : Circle → Prop} {o : Circle} {h a b r : ℝ}

/-- The vertical contact inequalities in the original orientation. -/
theorem contact_step_right (d : Defining γ ρ) (base : ∀ i, -h ≤ (γ i).im)
    (partners : ∀ i, K i → ∃ j, J j ∧ (i,j) ∈ inside γ ρ) :
    ContactStep J K (fun i => (γ i).re) (fun i => -(γ i).im) h := by
  intro i ki
  obtain ⟨j,hj,ins⟩ := partners i ki
  obtain ⟨p,q⟩ := inside_readings ins
  obtain ⟨_,k,_,_,ex,es⟩ := vertical_contacts d p
  obtain ⟨v,_,_,lo,_,_⟩ := vertical_contacts d q
  have bot := (base v).trans_lt lo
  refine ⟨j,hj,k,?_,?_,?_⟩ <;>
    simp [first,second,Complex.mul_re,Complex.mul_im] at ex es bot ⊢ <;> linarith

/-- Reflect the horizontal coordinate and exchange the two predictions
when the upper-arm mark is the second endpoint. -/
theorem contact_step_left (d : Defining γ ρ) (base : ∀ i, -h ≤ (γ i).im)
    (partners : ∀ i, K i → ∃ j, J j ∧ (j,i) ∈ inside γ ρ) :
    ContactStep J K (fun i => -(γ i).re) (fun i => -(γ i).im) h := by
  intro i ki
  obtain ⟨j,hj,ins⟩ := partners i ki
  obtain ⟨p,q⟩ := inside_readings ins
  obtain ⟨_,k,_,_,ex,es⟩ := vertical_contacts d q
  obtain ⟨v,_,_,lo,_,_⟩ := vertical_contacts d p
  have bot := (base v).trans_lt lo
  refine ⟨j,hj,k,?_,?_,?_⟩ <;>
    simp [first,second,Complex.mul_re,Complex.mul_im] at ex es bot ⊢ <;> linarith

/-- The rightward test uses the excursion a on the left half first. -/
theorem successive_contacts_right
    (d : Defining γ ρ) (origin : γ o = 0) (apex : K o)
    (cover : ∀ i, -(γ i).im < h → J i ∨ K i)
    (partners : ∀ i, K i → ∃ j, J j ∧ (i,j) ∈ inside γ ρ)
    (base : ∀ i, -h ≤ (γ i).im) (top : ∀ i, (γ i).im ≤ 0)
    (side : ∀ i, h * (γ i).re ≤ r * (-(γ i).im))
    (left : ∀ i, J i → (γ i).re ≤ 0 → h + (γ i).im ≤ a)
    (right : ∀ i, J i → 0 ≤ (γ i).re → h + (γ i).im ≤ b)
    (hp : 0 < h) (rp : 0 < r) (half : 2 * a ≤ h) (bn : 0 ≤ b)
    (n : ℕ) (room : (n : ℝ) * b ≤ h - a) :
    h * (((n : ℝ) + 1) * (h - a) - n * ((n : ℝ) + 1) / 2 * b) < r * (a + n * b) := by
  refine successive_contact_bound (contact_step_right d base partners) apex
    (by simp [origin]) (by simp [origin]) (fun i => neg_nonneg.mpr (top i))
    cover ?_ (contact_tail_of_halves half ?_ ?_) bn hp rp side n room
  · simpa only [sub_neg_eq_add] using left
  · simpa only [sub_neg_eq_add] using left
  · simpa only [sub_neg_eq_add] using right

/-- The leftward test uses the excursion b on the right half first.
Here r is the horizontal distance to the left base vertex. -/
theorem successive_contacts_left
    (d : Defining γ ρ) (origin : γ o = 0) (apex : K o)
    (cover : ∀ i, -(γ i).im < h → J i ∨ K i)
    (partners : ∀ i, K i → ∃ j, J j ∧ (j,i) ∈ inside γ ρ)
    (base : ∀ i, -h ≤ (γ i).im) (top : ∀ i, (γ i).im ≤ 0)
    (side : ∀ i, h * (-(γ i).re) ≤ r * (-(γ i).im))
    (left : ∀ i, J i → (γ i).re ≤ 0 → h + (γ i).im ≤ a)
    (right : ∀ i, J i → 0 ≤ (γ i).re → h + (γ i).im ≤ b)
    (hp : 0 < h) (rp : 0 < r) (half : 2 * b ≤ h) (an : 0 ≤ a)
    (n : ℕ) (room : (n : ℝ) * a ≤ h - b) :
    h * (((n : ℝ) + 1) * (h - b) - n * ((n : ℝ) + 1) / 2 * a) < r * (b + n * a) := by
  refine successive_contact_bound (contact_step_left d base partners) apex
    (by simp [origin]) (by simp [origin]) (fun i => neg_nonneg.mpr (top i))
    cover ?_ (contact_tail_of_halves half ?_ ?_) an hp rp side n room
  · simpa only [sub_neg_eq_add,neg_nonpos] using right
  · simpa only [sub_neg_eq_add,neg_nonpos] using right
  · simpa only [sub_neg_eq_add,neg_nonneg] using left

/-- With height one, both widths two and excursions 2/5 and 1/20,
neither global choice of partner orientation works. The rightward
contradiction already occurs on the first return. -/
theorem successive_contacts_example
    (d : Defining γ ρ) (origin : γ o = 0) (apex : K o)
    (cover : ∀ i, -(γ i).im < 1 → J i ∨ K i)
    (base : ∀ i, -1 ≤ (γ i).im) (top : ∀ i, (γ i).im ≤ 0)
    (side : ∀ i, |(γ i).re| ≤ 2 * (-(γ i).im))
    (left : ∀ i, J i → (γ i).re ≤ 0 → 1 + (γ i).im ≤ 2 / 5)
    (right : ∀ i, J i → 0 ≤ (γ i).re → 1 + (γ i).im ≤ 1 / 20) :
    ¬ ((∀ i, K i → ∃ j, J j ∧ (i,j) ∈ inside γ ρ) ∨
       (∀ i, K i → ∃ j, J j ∧ (j,i) ∈ inside γ ρ)) := by
  rintro (p|p)
  · have bad := successive_contacts_right (r := 2) d origin apex cover p base top
      (fun i => by rw [one_mul]; exact (le_abs_self _).trans (side i))
      left right one_pos (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
    norm_num at bad
  · have bad := successive_contacts_left (r := 2) d origin apex cover p base top
      (fun i => by rw [one_mul]; exact (neg_le_abs _).trans (side i))
      left right one_pos (by norm_num) (by norm_num) (by norm_num) 0 (by norm_num)
    norm_num at bad

end Curve
end SquarePeg.Quadrant
