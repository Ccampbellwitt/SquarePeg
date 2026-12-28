import SquarePeg.ArcReturnThreeCorners

/-! Three vertices admitting supporting quadrants. The formal separation
premise records the cyclic order of boundary contacts on the convex hull. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped unitInterval Topology

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}

def Quadrant (γ : Circle → ℂ) (ρ : ℂ → ℝ) (Z : ℂ) :=
  ∃ e : ℂ, e ≠ 0 ∧
    (∀ X ∈ range γ, 0 ≤ (e*(X-Z)).re ∧ 0 ≤ (e*(X-Z)).im) ∧
    (∀ X, 0 < ρ X → 0 < (e*(X-Z)).re ∧ 0 < (e*(X-Z)).im)

theorem quadrant_finish {U V : ℂ} (g : Quadrant γ ρ V) (hu : U ∈ range γ)
    (q : 0 < ρ (fourth U V)) : False := by
  obtain ⟨e,_,cone,inside⟩ := g
  have a := (inside _ q).2
  have j : e*(fourth U V-V) = -(Complex.I*(e*(U-V))) := by unfold fourth; ring
  rw [j,Complex.neg_im,Complex.I_mul_im] at a
  exact (not_lt_of_ge (cone _ hu).1) (neg_pos.mp a)

theorem quadrant_third {U V : ℂ} (g : Quadrant γ ρ (third U V)) (hu : U ∈ range γ)
    (q : 0 < ρ (fourth U V)) : False := by
  obtain ⟨e,_,cone,inside⟩ := g
  have a := (inside _ q).1
  have j : e*(fourth U V-third U V) = Complex.I*(e*(U-third U V)) := by
    unfold third fourth
    linear_combination e*(V-U)*Complex.I_mul_I
  rw [j,Complex.I_mul_re] at a
  exact (not_lt_of_ge (cone _ hu).2) (neg_pos.mp a)

/-- Explicit topological input. For two quadrant vertices X and Z one
can distinguish the two complementary arcs by a continuous signed
function. V and Y are on opposite arcs when the right vertex is X. -/
def CornerOrder (γ : Circle → ℂ) (ρ : ℂ → ℝ) :=
  ∀ X ∈ range γ, ∀ Z ∈ range γ, X ≠ Z → Quadrant γ ρ X → Quadrant γ ρ Z →
    ∃ f : ℂ → ℝ, Continuous f ∧
      (∀ T ∈ range γ, f T = 0 → T = X ∨ T = Z) ∧
      (∀ V ∈ range γ, V ≠ X → third X V ∈ range γ → 0 < ρ (fourth X V) →
        f V * f (third X V) < 0)

def sideProduct (γ : Circle → ℂ) (f : ℂ → ℝ) (p : MarkData) :=
  f (finish γ p) * f (third (start γ p) (finish γ p))

theorem product_cont (c : Continuous γ) {f : ℂ → ℝ} (cf : Continuous f) :
    Continuous (sideProduct γ f) := by
  have ca : Continuous fun p : MarkData => p.1.2 := continuous_snd.comp continuous_fst
  have a : Continuous (start γ) := c.comp ca
  have b : Continuous (finish γ) := c.comp (rot_c ca (continuous_fst.comp continuous_fst))
  exact (cf.comp b).mul (cf.comp (a.add (continuous_const.mul (b.sub a))))

theorem product_off {f : ℂ → ℝ} {b : Bool} {p : MarkData} (g : Good γ ρ true b p)
    (zero : ∀ T ∈ range γ, f T = 0 → Quadrant γ ρ T) :
    sideProduct γ f p ≠ 0 := by
  have h := good_data g
  have a : 0 < ρ (fourth (start γ p) (finish γ p)) := h.2
  have m : start γ p ∈ range γ := mem_range_self _
  exact mul_ne_zero
    (fun e => quadrant_finish (zero _ (mem_range_self _) e) m a)
    (fun e => quadrant_third (zero _ h.1 e) m a)

variable {u : Circle × Circle} {x : Circle}

/-- If a marked point is distinct from both tips, the sweep attains it
as a first or second vertex, while a continuous product initially positive
at the lower limiting tip is positive at the first witness of the sweep. -/
theorem positive_start (c : Continuous γ) (ends : Tips γ ρ true u)
    (a : Avoid u x) {f : ℂ → ℝ} (cf : Continuous f) (nz : f (γ u.1) ≠ 0) :
    ∃ (b : Bool) (S : Set MarkData), IsConnected S ∧ (∀ p ∈ S, Good γ ρ true b p) ∧
      (∃ p ∈ S, 0 < sideProduct γ f p) ∧ (∃ p ∈ S, x = p.1.2 ∨ x = rot p.1.2 p.1.1) := by
  let E := ℝ × Circle × Circle
  let l : E → MarkData := fun e => ((e.1,e.2.1),0,0)
  let L := fun e : E => monitor e.2.1 e.1 x x x
  let R := fun e : E => monitor e.2.2 (1-e.1) x x x
  have cl : Continuous L := monitor_cont continuous_const continuous_const continuous_const
    (continuous_fst.comp continuous_snd) continuous_fst
  have cr : Continuous R := monitor_cont continuous_const continuous_const continuous_const
    (continuous_snd.comp continuous_snd) (continuous_const.sub continuous_fst)
  have cp : Continuous (fun e => sideProduct γ f (l e)) :=
    (product_cont c cf).comp
      ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk continuous_const)
  let e : E := (0,u)
  have left : L e < 0 := sparse_left (triple_safe a).1
  have right : 0 < R e := by
    change 0 < monitor u.2 (1-0) x x x
    rw [sub_zero]
    exact sparse_right (triple_safe a).2
  have startp : 0 < sideProduct γ f (l e) := by
    simpa [sideProduct,finish,start,l,e,third,pow_two] using sq_pos_of_ne_zero nz
  have op : IsOpen (({p | L p < 0} ∩ {p | 0 < R p}) ∩ {p | 0 < sideProduct γ f (l p)}) :=
    ((isOpen_lt cl continuous_const).inter (isOpen_lt continuous_const cr)).inter
    (isOpen_lt continuous_const cp)
  obtain ⟨δ,dp,ball⟩ := Metric.isOpen_iff.mp op e ⟨⟨left,right⟩,startp⟩
  obtain ⟨h,v,d,b,S,_,cn,all,⟨i,hi⟩,⟨j,hj⟩⟩ := ends δ dp
  obtain ⟨⟨lo,up⟩,s⟩ := ball d
  have cm : Continuous (fun p : MarkData => monitor p.1.2 p.1.1 x x x) :=
    monitor_cont continuous_const continuous_const continuous_const
      (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_fst)
  obtain ⟨p,hp,z⟩ := cn.isPreconnected.intermediate_value hi hj cm.continuousOn
    (show (0:ℝ) ∈ Icc (L (h,v)) (R (h,v)) from ⟨lo.le,up.le⟩)
  exact ⟨b,S,cn,all,⟨_,hi,s⟩,p,hp,triple_hit z⟩

theorem other_tip (c : Continuous γ) (inj : Function.Injective γ)
    (ends : Tips γ ρ true u) (order : CornerOrder γ ρ)
    (a : Avoid u x) (gx : Quadrant γ ρ (γ x))
    {y : Circle} (xy : x ≠ y) (gy : Quadrant γ ρ (γ y)) : y = u.1 := by
  by_contra ne
  obtain ⟨f,cf,zero,split⟩ :=
    order _ (mem_range_self _) _ (mem_range_self _) (inj.ne xy) gx gy
  have nz : f (γ u.1) ≠ 0 := by
    intro bad
    rcases zero _ (mem_range_self _) bad with b|b
    · exact a.1 (inj b.symm)
    exact ne (inj b.symm)
  obtain ⟨b,S,cn,all,⟨q,hq,up⟩,⟨p,hp,e⟩⟩ := positive_start c ends a cf nz
  have info := good_data (all p hp)
  have ins : 0 < ρ (fourth (start γ p) (finish γ p)) := info.2
  have h : start γ p = γ x := by
    rcases e with a1|a1
    · exact congrArg γ a1.symm
    have corner : Quadrant γ ρ (finish γ p) := by
      unfold finish
      rw [← a1]
      exact gx
    exact (quadrant_finish corner (mem_range_self _) ins).elim
  have low : sideProduct γ f p < 0 := by
    have he : finish γ p ≠ start γ p := inj.ne (rot_ne _ (all p hp).1)
    obtain ⟨v,_⟩ := info
    unfold sideProduct
    rw [h] at v he ins ⊢
    exact split _ (mem_range_self _) he v ins
  obtain ⟨w,hw,eq⟩ := cn.isPreconnected.intermediate_value hp hq (product_cont c cf).continuousOn
    (show (0:ℝ) ∈ Icc (sideProduct γ f p) (sideProduct γ f q) from ⟨low.le,up.le⟩)
  apply product_off (all w hw) _ eq
  intro T ht t
  rcases zero T ht t with rfl|rfl
  · exact gx
  exact gy

theorem three_avoid (u : Circle × Circle) {x y z : Circle}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Avoid u x ∨ Avoid u y ∨ Avoid u z := by
  by_contra! h
  have fail (a : Circle) (bad : ¬ Avoid u a) : a = u.1 ∨ a = u.2 := by
    by_contra! k
    exact bad k
  have ax := fail x h.1
  have by' := fail y h.2.1
  have cz := fail z h.2.2
  rcases ax with hx|hx
  · have hy := by'.resolve_left (fun k => xy (hx.trans k.symm))
    have hz := cz.resolve_left (fun k => xz (hx.trans k.symm))
    exact yz (hy.trans hz.symm)
  have hy := by'.resolve_right (fun k => xy (hx.trans k.symm))
  have hz := cz.resolve_right (fun k => xz (hx.trans k.symm))
  exact yz (hy.trans hz.symm)

theorem square_of_three_quadrants (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (wrap : ¬ Exchange.HasCenteredSquare (range γ) →
      RelativePhase.Essential ∅ (test γ ρ (1/2)))
    (order : CornerOrder γ ρ)
    {x y z : Circle} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : Quadrant γ ρ (γ x)) (b : Quadrant γ ρ (γ y)) (d : Quadrant γ ρ (γ z)) :
    Exchange.HasCenteredSquare (range γ) := by
  by_contra miss
  obtain ⟨u,e⟩ := get_tips c inj cr pos bd miss (wrap miss) true
  rcases three_avoid u xy xz yz with h|h|h
  · exact yz ((other_tip c inj e order h a xy b).trans (other_tip c inj e order h a xz d).symm)
  · exact xz ((other_tip c inj e order h b xy.symm a).trans (other_tip c inj e order h b yz d).symm)
  exact xy ((other_tip c inj e order h d xz.symm a).trans (other_tip c inj e order h d yz.symm b).symm)
end SquarePeg.ArcReturn
