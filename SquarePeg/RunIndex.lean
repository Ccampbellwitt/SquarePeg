import SquarePeg.RunSeries

/-! A binary change across the two sectors supplies the initial index. -/
noncomputable section
namespace SquarePeg.Run
open Set LocalDegree

variable {r : Plane → ℝ} {T : Set Plane} {p q : Plane} {A B : Plane → ℤ}

theorem charge_cont (neg : ContinuousOn A {z ∈ T | r z ≤ 0})
    (pos : ContinuousOn B {z ∈ T | 0 ≤ r z}) :
    ContinuousOn (fun z => A z - B z) {z ∈ T | r z = 0} :=
  (neg.mono (fun _ h => ⟨h.1,h.2.le⟩)).sub (pos.mono (fun _ h => ⟨h.1,h.2.ge⟩))

theorem initial (neg : ContinuousOn A {z ∈ T | r z ≤ 0})
    (pos : ContinuousOn B {z ∈ T | 0 ≤ r z})
    (hp : r p ≤ 0) (hq : r q ≤ 0) (ne : A p ≠ A q)
    (w : Window r (fun z => A z - B z) p q) (s : w.D ⊆ T) :
    w.test.weight.val univ ≠ 0 := by
  let P : Potential (r ∘ (Subtype.val : w.D → Plane)) :=
    ⟨A ∘ Subtype.val,B ∘ Subtype.val,
      neg.comp continuous_subtype_val.continuousOn (fun z h => ⟨s z.property,h⟩),
      pos.comp continuous_subtype_val.continuousOn (fun z h => ⟨s z.property,h⟩)⟩
  rw [w.test.total P (fun _ => rfl)]
  change (if r p ≤ 0 then A p else B p) - (if r q ≤ 0 then A q else B q) ≠ 0
  rw [if_pos hp,if_pos hq]
  exact sub_ne_zero.mpr ne

/-- A strict exterior comparison can start at a connected set
with the given limit on the diagonal. -/
def Outside (r : Plane → ℝ) (T : Set Plane) (p : Plane) (a : ℝ) : Prop :=
  ∃ S ⊆ T, IsPreconnected S ∧ p ∈ S ∧ (a,a) ∈ closure S ∧ ∀ z ∈ S, r z < 0

theorem Outside.left {a : ℝ} (o : Outside r T p a) : r p < 0 := by
  obtain ⟨_,_,_,h,_,l⟩ := o
  exact l _ h

theorem Outside.free {a : ℝ} (o : Outside r T p a) (j : Plane → ℤ) : End r j T p a := by
  obtain ⟨S,s,c,h,d,l⟩ := o
  exact ⟨S,s,c,h,d,fun z m e => ((l z m).ne e).elim⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Earlier.of_outside {γ : ℝ → E} {ρ : E → ℝ} {F : Plane → E} {g : Plane → ℝ}
    {k a b : ℝ} (h : Earlier γ ρ F g T (fun z => A z - B z) k)
    (neg : ContinuousOn A {z ∈ T | (ρ ∘ F) z ≤ 0})
    (pos : ContinuousOn B {z ∈ T | 0 ≤ (ρ ∘ F) z})
    (l : Outside (ρ ∘ F) T p a) (u : Outside (ρ ∘ F) T q b) (ne : A p ≠ A q) :
    Many γ ρ F g T (fun z => A z - B z) k :=
  h.all_scales (l.free _) (u.free _) (initial neg pos l.left.le u.left.le ne)

end SquarePeg.Run
