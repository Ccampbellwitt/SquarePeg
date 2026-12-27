import SquarePeg.ArcReturnTiltBand
/-! Any local continuous separator in the two endpoint parameters is
forced at a common end, for every continuous logarithmic weight. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real Filter
open scoped Topology
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {l G : PairSpace → ℝ} {b : Bool} {m z : Circle}

structure Gate (b : Bool) (G : PairSpace → ℝ) : Prop where
  cont : Continuous G
  tip : ∀ a, toward b a = 1 → 0 < G (a,a)
  small : ∀ p, 0 ≤ G p → 1/2 < toward b p.1 ∧ 1/2 < toward b p.2

theorem Gate.mid (a : Gate b G) (w : Circle) : G (w,rot w (1/2)) < 0 := by
  have e : toward b (rot w (1/2)) = -toward b w := by
    have v : px (rot w (1/2)) = -px w := by rw [px,opposite,Complex.neg_re]; rfl
    unfold toward; rw [v]; split <;> rfl
  apply lt_of_not_ge
  intro y
  obtain ⟨l,r⟩ := a.small _ y
  change 1/2 < toward b w at l
  change 1/2 < toward b (rot w (1/2)) at r
  linarith

def Hits (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (l G : PairSpace → ℝ) :=
  ∃ p : PairSpace, G p = 0 ∧ Directed b p ∧ Inner ρ (exp (l p)) (γ p.1) (γ p.2)

theorem TiltReaches.hit (h : TiltReaches γ ρ l b m z) (g : Gate b G) :
    Hits γ ρ b l G := by
  have near : ∀ᶠ p : Circle × Circle × Circle in 𝓝 (m,z,z), 0 < G p.2 :=
    (isOpen_lt continuous_const (g.cont.comp continuous_snd)).eventually_mem (g.tip z h.end_value)
  obtain ⟨a,v,r,K,ok,i,j,hp⟩ := h.choose near
  obtain ⟨p,mem,e⟩ := ok.1.isPreconnected.intermediate_value i j g.cont.continuousOn
    (show (0:ℝ) ∈ Icc _ _ from ⟨(g.mid a).le,hp.le⟩)
  exact ⟨p,e,(ok.2 p mem).1,(ok.2 p mem).2.1⟩

def BalancedEnd (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) :=
  ∀ l : PairSpace → ℝ, Continuous l → ∀ G, Gate b G → Hits γ ρ b l G

theorem balanced_end (c : Continuous γ) (inj : Function.Injective γ)
    (cr : Continuous ρ) (pos : Positive γ ρ) (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ)
    (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (wrap : RelativePhase.Essential ∅ (test γ ρ (1/2))) (s : SplitSlab γ) :
    ∃ b, BalancedEnd γ ρ b := by
  by_contra! n
  have u := n true
  have v := n false
  unfold BalancedEnd at u v
  push_neg at u v
  obtain ⟨f,cf,F,hF,badF⟩ := u
  obtain ⟨g,cg,H,hH,badH⟩ := v
  let w := fun p : PairSpace => max 0 (min 1 (px p.1 + 1/2))
  have cw : Continuous w := continuous_const.max
    (continuous_const.min ((px_c.comp continuous_fst).add continuous_const))
  let l := fun p => w p * f p + (1 - w p) * g p
  have cl : Continuous l := (cw.mul cf).add ((continuous_const.sub cw).mul cg)
  obtain ⟨b,m,z,h⟩ := tilt_reach c inj cr bd miss wrap cl s (open_slab c pos bd s)
  cases b
  · obtain ⟨p,e,d,a⟩ := h.hit hH
    have t : 1/2 < -px p.1 := (hH.small p e.ge).1
    have w0 : w p = 0 := max_eq_left (min_le_of_right_le (by linarith))
    exact badH ⟨p,e,d,by simpa [l,w0] using a⟩
  obtain ⟨p,e,d,a⟩ := h.hit hF
  have t : 1/2 < px p.1 := (hF.small p e.ge).1
  have w1 : w p = 1 := by
    unfold w
    rw [min_eq_left (by linarith : 1 ≤ px p.1 + 1/2),max_eq_right zero_le_one]
  exact badF ⟨p,e,d,by simpa [l,w1] using a⟩

def Patch (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (G : PairSpace → ℝ) :=
  {p : PairSpace | G p = 0 ∧ 0 ≤ across b p.1 ∧ across b p.2 ≤ 0 ∧
    0 ≤ fy γ ρ p ∧ 0 ≤ fq γ ρ p}

theorem Gate.compact (a : Gate b G) (c : Continuous γ) (cr : Continuous ρ) :
    IsCompact (Patch γ ρ b G) :=
  ((isClosed_eq a.cont continuous_const).inter
    ((isClosed_le continuous_const ((across_c b).comp continuous_fst)).inter
      ((isClosed_le ((across_c b).comp continuous_snd) continuous_const).inter
        ((isClosed_le continuous_const (values_c c cr).1).inter
          (isClosed_le continuous_const (values_c c cr).2))))).isCompact

theorem Gate.distinct (a : Gate b G) {p : PairSpace} (u : p ∈ Patch γ ρ b G) :
    p.1 ≠ p.2 := by
  obtain ⟨x,y⟩ := p
  rintro (e : x = y)
  subst y
  obtain ⟨h,j,k,_⟩ := u
  have n : across b x = 0 := le_antisymm k j
  have d : 1/2 < toward b x := (a.small _ h.ge).1
  have v : toward b x * toward b x + across b x * across b x = 1 := by
    cases b <;> simpa [toward,across] using unit_eq x
  rw [n] at v
  exact (a.tip x (by nlinarith)).ne' h

theorem BalancedEnd.bridge (h : BalancedEnd γ ρ b) (c : Continuous γ)
    (cr : Continuous ρ) (g : Gate b G) : AxisBridge (Patch γ ρ b G) (fy γ ρ) (fq γ ρ) := by
  apply axis_bridge (g.compact c cr) (values_c c cr).1 (values_c c cr).2
    (fun _ a => a.2.2.2)
  intro l cl
  obtain ⟨p,e,d,i⟩ := h l cl G g
  obtain ⟨a,v⟩ := along_order d
  exact ⟨p,⟨e,a.le,v.le,i.1.le,i.2.1.le⟩,i.2.2.symm⟩

end SquarePeg.ArcReturn
