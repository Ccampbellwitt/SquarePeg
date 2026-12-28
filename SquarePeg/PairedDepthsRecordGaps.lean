import SquarePeg.PairedDepthsBend

/-!
# A single record gap on a connected family with nonnegative changes

A connected set of genuine inner inputs admits an auxiliary connected
set of southwest comparisons projecting onto the entire input set.
The three disjoint orders of a bent comparison cannot interchange.
This proof requires no regularity of the root sets.
-/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

theorem uniform_order {K : Set X} (nk : IsPreconnected K)
    {f g : X → ℝ} (cf : Continuous f) (cg : Continuous g)
    (ne : ∀ p ∈ K, f p ≠ g p) :
    (∀ p ∈ K, f p < g p) ∨ (∀ p ∈ K, g p < f p) := by
  by_contra! h
  obtain ⟨⟨p,hp,a⟩,⟨q,hq,b⟩⟩ := h
  obtain ⟨z,hz,e⟩ := nk.intermediate_value₂ hq hp cf.continuousOn cg.continuousOn b a
  exact ne z hz e

def Avoids (f : ℝ → ℝ) (r : X → ℝ) : Prop := ∀ i, ¬ RecordAt f (r i)

def OrderedGaps (f g : ℝ → ℝ) (r x : X → ℝ) : Prop :=
  Avoids (complementHeight f) (fun i => outerLeft f g (r i) (x i)) ∨
  Avoids (complementHeight g) x ∨ Avoids g x

variable [CompactSpace X] [ConnectedSpace X]
  {f g : ℝ → ℝ} {L : ℝ} {r x : X → ℝ}

/-- Only the sign of the chosen angular level is needed. The same
lemma applies in reverse order by reversing that sign. -/
theorem ordered_gaps (hf : InCone f) (hg : InCone g)
    (cf : Continuous f) (cg : Continuous g) (cr : Continuous r) (cx : Continuous x)
    (rp : ∀ i, 0 < r i) (xp : ∀ i, 0 < x i) (size : ∀ i, r i+x i ≤ L)
    {φ : ℝ × ℝ → ℝ} (cφ : ContinuousOn φ (chart L))
    (axis : ∀ y ∈ Ioc 0 L, 0 < φ (y,0))
    (ray : ∀ p ∈ chart L, φ p = 0 → innerLeft f g p.1 p.2 < 0)
    (below : ∀ i, φ (r i,x i) < 0) (good : ∀ i, 0 ≤ innerLeft f g (r i) (x i)) :
    OrderedGaps f g r x := by
  let y := fun p : X × I => (p.2 : ℝ) * x p.1
  let B := fun p : X × I => bend g (r p.1) (x p.1) (y p)
  let u := fun p : X × I => outerLeft f g (B p) (y p)
  let s := fun p : X × I => outerLeft f g (r p.1) (x p.1)
  have cy : Continuous y := by unfold y; fun_prop
  have cb : Continuous B := by unfold B bend; fun_prop
  have cu : Continuous u := by unfold u outerLeft; fun_prop
  have cs : Continuous s := by unfold s outerLeft; fun_prop
  have yi (p : X × I) : y p ∈ Icc 0 (x p.1) :=
    ⟨mul_nonneg p.2.property.1 (xp p.1).le,
      mul_le_of_le_one_left (xp p.1).le p.2.property.2⟩
  have ok (p : X × I) : (B p,y p) ∈ chart L :=
    bend_chart hg (rp _) (xp _) (size _) (yi p)
  let G := fun p => φ (B p,y p)
  have cG : Continuous G := cφ.comp_continuous (cb.prodMk cy) ok
  have lo (i : X) : G (i,1) < 0 := by
    simpa [G,B,y,bend] using below i
  have hi (i : X) : 0 < G (i,0) := by
    have eq : y (i,0) = 0 := by simp [y]
    have ep : 0 < B (i,0)+y (i,0) := (ok (i,0)).2.2
    unfold G
    rw [eq] at ep ⊢
    exact axis _ ⟨by linarith,(ok (i,0)).1.2⟩
  obtain ⟨K,_,nk,roots,onto⟩ := Exchange.continuum_projection G cG 1 0 lo hi
  have cases (p : X × I) (hp : p ∈ K) :
      (u p < s p ∧ ¬ RecordAt (complementHeight f) (s p)) ∨
      (s p < u p ∧ g (y p) < g (x p.1) ∧ ¬ RecordAt (complementHeight g) (x p.1)) ∨
      (s p < u p ∧ g (x p.1) < g (y p) ∧ ¬ RecordAt g (x p.1)) := by
    have bad : innerLeft f g (B p) (y p) < 0 := ray _ (ok p) (roots p hp)
    have ne : y p ≠ x p.1 := by
      intro e
      have eq : B p = r p.1 := by simp [B,e,bend]
      rw [e,eq] at bad
      exact bad.not_le (good _)
    exact bent_records hf hg (rp p.1) ⟨(yi p).1,(yi p).2.lt_of_ne ne⟩ (good p.1) bad
  have ne (p) (hp : p ∈ K) : u p ≠ s p := by
    rcases cases p hp with c|c|c
    · exact c.1.ne
    · exact c.1.ne'
    exact c.1.ne'
  rcases uniform_order nk.isPreconnected cu cs ne with down|up
  · left
    intro i
    obtain ⟨t,ht⟩ := onto i
    have h := down _ ht
    rcases cases _ ht with c|c|c
    · exact c.2
    · exact (h.not_le c.1.le).elim
    exact (h.not_le c.1.le).elim
  right
  have neG (p) (hp : p ∈ K) : g (y p) ≠ g (x p.1) := by
    rcases cases p hp with c|c|c
    · exact ((up _ hp).not_le c.1.le).elim
    · exact c.2.1.ne
    exact c.2.1.ne'
  rcases uniform_order nk.isPreconnected (cg.comp cy) ((cg.comp cx).comp continuous_fst)
      neG with low|high
  · left
    intro i
    obtain ⟨t,ht⟩ := onto i
    rcases cases _ ht with c|c|c
    · exact ((up _ ht).not_le c.1.le).elim
    · exact c.2.2
    exact ((low _ ht).not_le c.2.1.le).elim
  right
  intro i
  obtain ⟨t,ht⟩ := onto i
  rcases cases _ ht with c|c|c
  · exact ((up _ ht).not_le c.1.le).elim
  · exact ((high _ ht).not_le c.2.1.le).elim
  exact c.2.2

end SquarePeg.ArcReturn.PairedDepths
end
