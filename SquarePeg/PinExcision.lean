import SquarePeg.WeightedExcursion

/-! Compare two scalar tests on their disagreement set only.
Zeros and even closed intervals of common zeros need no perturbation. -/
noncomputable section
namespace SquarePeg.PinExcision

open Set LocalDegree WeightedExcursion

variable {X : Type*} [TopologicalSpace X]
variable {f g : X → ℝ} {S : Set X} {j : X → ℤ}

/-- A common jump needs to extend continuously only where the
two tests can have different signs. -/
structure Match (P : Potential f) (Q : Potential g) (S : Set X) (j : X → ℤ) : Prop where
  first : ∀ x ∈ S, f x = 0 → P.neg x - P.pos x = j x
  second : ∀ x ∈ S, g x = 0 → Q.neg x - Q.pos x = j x
  con : ContinuousOn j (S ∩ {x | f x * g x ≤ 0})

def shifted (P : Potential f) (j : X → ℤ) (x : X) : ℤ :=
  if f x ≤ 0 then P.neg x - j x else P.pos x

theorem pos_read (P : Potential f) {x : X} (h : 0 ≤ f x)
    (e : f x = 0 → P.neg x - P.pos x = j x) :
    shifted P j x = P.pos x := by
  unfold shifted
  split
  · specialize e (le_antisymm (by assumption) h)
    omega
  rfl

theorem neg_read (P : Potential f) (j : X → ℤ) {x : X} (h : f x ≤ 0) :
    shifted P j x = P.neg x - j x := if_pos h

theorem glue {P : Potential f} {Q : Potential g} (cf : Continuous f) (cg : Continuous g)
    (hs : IsClosed S) (h : Match P Q S j) :
    ContinuousOn (fun x => shifted P j x - shifted Q j x) S := by
  let F := fun x => shifted P j x - shifted Q j x
  have union (T : Set X) (u : X → ℝ) :
      T ∩ {x | u x ≤ 0} ∪ T ∩ {x | 0 ≤ u x} = T := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_setOf_eq,← and_or_left,le_total,and_true]
  have neg : ContinuousOn F (S ∩ {x | f x ≤ 0}) := by
    let T := S ∩ {x | f x ≤ 0}
    have c : IsClosed T := hs.inter (isClosed_le cf continuous_const)
    rw [← union (S ∩ _) g]
    apply ContinuousOn.union_of_isClosed _ _ (c.inter (isClosed_le cg continuous_const))
      (c.inter (isClosed_le continuous_const cg))
    · apply ((P.cn.mono (fun _ hx => hx.1.2)).sub
        (Q.cn.mono (fun _ hx => hx.2))).congr
      intro x hx
      unfold F
      rw [neg_read P j hx.1.2,neg_read Q j hx.2]
      exact sub_sub_sub_cancel_right _ _ _
    apply (((P.cn.mono (fun _ hx => hx.1.2)).sub
      (h.con.mono (fun x hx => ⟨hx.1.1,show f x * g x ≤ 0 from
        mul_nonpos_of_nonpos_of_nonneg hx.1.2 hx.2⟩))).sub
      (Q.cp.mono (fun _ hx => hx.2))).congr
    intro x hx
    unfold F
    rw [neg_read P j hx.1.2,pos_read Q hx.2 (h.second x hx.1.1)]
  have pos : ContinuousOn F (S ∩ {x | 0 ≤ f x}) := by
    let T := S ∩ {x | 0 ≤ f x}
    have c : IsClosed T := hs.inter (isClosed_le continuous_const cf)
    rw [← union (S ∩ _) g]
    apply ContinuousOn.union_of_isClosed _ _ (c.inter (isClosed_le cg continuous_const))
      (c.inter (isClosed_le continuous_const cg))
    · apply ((P.cp.mono (fun _ hx => hx.1.2)).sub
        ((Q.cn.mono (fun _ hx => hx.2)).sub
          (h.con.mono (fun x hx => ⟨hx.1.1,show f x * g x ≤ 0 from
            mul_nonpos_of_nonneg_of_nonpos hx.1.2 hx.2⟩)))).congr
      intro x hx
      unfold F
      rw [pos_read P hx.1.2 (h.first x hx.1.1),neg_read Q j hx.2]
    apply ((P.cp.mono (fun _ hx => hx.1.2)).sub
      (Q.cp.mono (fun _ hx => hx.2))).congr
    intro x hx
    unfold F
    rw [pos_read P hx.1.2 (h.first x hx.1.1),pos_read Q hx.2 (h.second x hx.1.1)]
  rw [← union S f]
  exact neg.union_of_isClosed pos (hs.inter (isClosed_le cf continuous_const))
    (hs.inter (isClosed_le continuous_const cf))

variable {P : Potential f} {Q : Potential g} {x y u v : X}

def Align (P : Potential f) (Q : Potential g) (j : X → ℤ) (x y : X) : Prop :=
  P.value x - Q.value y = shifted P j x - shifted Q j x

theorem ignore (P : Potential f) (Q : Potential g) (e : j x = 0) :
    Align P Q j x x := by simp [Align,Potential.value,shifted,e]

/-- Cuts may vary independently in a band. Zeros between them
are allowed on the indicated weak side. -/
theorem moving_cut (h : Match P Q S j) {K : Set X} (ck : IsPreconnected K)
    (a : x ∈ K) (b : y ∈ K) (mx : x ∈ S)
    (side : (f x < 0 ∧ ∀ z ∈ K, g z ≤ 0) ∨
      (0 < f x ∧ 0 < g y ∧ ∀ z ∈ K, 0 ≤ g z)) :
    Align P Q j x y := by
  unfold Align Potential.value
  rcases side with ⟨l,m⟩|⟨l,p,m⟩
  · have e := ck.constant (Q.cn.mono (fun z hz => m z hz)) a b
    rw [if_pos l.le,if_pos (m _ b),neg_read P j l.le,neg_read Q j (m _ a),e]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  have e := ck.constant (Q.cp.mono (fun z hz => m z hz)) a b
  rw [if_neg (not_le.mpr l),if_neg (not_le.mpr p),
    pos_read P l.le (h.first x mx),pos_read Q (m _ a) (h.second x mx),e]

theorem outside (cf : Continuous f) (cg : Continuous g)
    (hs : IsClosed S) (cs : IsPreconnected S) (h : Match P Q S j)
    (mx : x ∈ S) (mu : u ∈ S)
    (a : Align P Q j x y) (b : Align P Q j u v) :
    P.index x u = Q.index y v := by
  have e := cs.constant (glue cf cg hs h) mx mu
  change shifted P j x - shifted Q j x = shifted P j u - shifted Q j u at e
  unfold Align at a b
  unfold Potential.index
  omega

section
variable {a b : ℝ}

/-- A local selection. The condition on the open set, for instance
a prescribed color with nonzero winding, holds on the whole arc. -/
structure Window (f : ℝ → ℝ) (P : Potential f) (a b : ℝ) (U : Set ℝ) : Prop where
  order : a ≤ b
  left : f a = 0 → P.neg a - P.pos a = 0
  right : f b = 0 → P.neg b - P.pos b = 0
  op : IsOpen U
  sel : ∀ x ∈ Icc a b, f x = 0 → P.neg x - P.pos x ≠ 0 → x ∈ U

def Change (f : ℝ → ℝ) (a b : ℝ) (U : Set ℝ) : Prop :=
  ∃ p q, a < p ∧ p < q ∧ q < b ∧ Icc p q ⊆ U ∧ Opp (f p) (f q)

/-- Compare the far parts of two cyclic tests before selecting
a sign-changing subarc on one of the two near parts. In applications
the two whole indices have different parity. -/
theorem localize {f g : ℝ → ℝ} {P : Potential f} {Q : Potential g}
    {j : ℝ → ℤ} {S U V : Set ℝ} {x y u v : ℝ}
    (cf : Continuous f) (cg : Continuous g) (hs : IsClosed S) (cs : IsPreconnected S)
    (h : Match P Q S j) (mx : x ∈ S) (mu : u ∈ S)
    (l : Align P Q j x y) (r : Align P Q j u v)
    (aP : Window f P u a U) (bQ : Window g Q v b V)
    (neq : P.index x a ≠ Q.index y b) :
    Change f u a U ∨ Change g v b V := by
  have eq := outside cf cg hs cs h mx mu l r
  by_cases hp : P.index u a = 0
  · have hq : Q.index v b ≠ 0 := by
      unfold Potential.index at *
      omega
    exact Or.inr (local_change_at_cuts cg Q bQ.order bQ.left bQ.right hq V bQ.op bQ.sel)
  exact Or.inl (local_change_at_cuts cf P aP.order aP.left aP.right hp U aP.op aP.sel)

end

end SquarePeg.PinExcision
end
