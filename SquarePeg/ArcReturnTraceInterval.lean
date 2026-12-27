import SquarePeg.ArcReturnContactArc

/-! For graph tips a connected vertical contact set gives an interval
of positive residuals with different vanishing coordinates at the ends. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
variable {γ : Circle → ℂ} {ρ : ℂ → ℝ} {b : Bool} {t r : ℝ} {u v : Circle} {f g : ℝ → ℝ}

def ExchangeInterval (f g : ℝ → ℝ) (r : ℝ) :=
  ∃ x y : ℝ, 0 < x ∧ x < y ∧ y ≤ r ∧ f x = 0 ∧ 0 < g x ∧ 0 < f y ∧ g y = 0 ∧
    ∀ a ∈ Ioo x y, 0 < f a ∧ 0 < g a

theorem trim_interval (cf : Continuous f) (cg : Continuous g)
    {x y : ℝ} (xp : 0 < x) (xy : x ≤ y) (yr : y ≤ r) (fx : f x = 0) (gy : g y = 0)
    (all : ∀ a ∈ Icc x y, 0 ≤ f a ∧ 0 ≤ g a ∧ 0 < f a + g a) :
    ExchangeInterval f g r := by
  let K := Icc x y ∩ {a | f a = 0}
  have ck : IsCompact K := isCompact_Icc.inter_right (isClosed_eq cf continuous_const)
  obtain ⟨s,⟨hs,fs⟩,best⟩ := ck.exists_isMaxOn ⟨x,⟨le_rfl,xy⟩,fx⟩ continuous_id.continuousOn
  let L := Icc s y ∩ {a | g a = 0}
  have cl : IsCompact L := isCompact_Icc.inter_right (isClosed_eq cg continuous_const)
  obtain ⟨z,⟨hz,gz⟩,least⟩ := cl.exists_isMinOn ⟨y,⟨hs.2,le_rfl⟩,gy⟩ continuous_id.continuousOn
  change f s = 0 at fs
  change g z = 0 at gz
  have hp : 0 < g s := by simpa [fs] using (all s hs).2.2
  have hq : 0 < f z := by simpa [gz] using (all z ⟨hs.1.trans hz.1,hz.2⟩).2.2
  have sz : s < z := lt_of_le_of_ne hz.1 (by intro e; rw [e,gz] at hp; exact lt_irrefl _ hp)
  refine ⟨s,z,xp.trans_le hs.1,sz,hz.2.trans yr,fs,hp,hq,gz,?_⟩
  rintro a ⟨sa,az⟩
  have h : a ∈ Icc x y := ⟨hs.1.trans sa.le,az.le.trans hz.2⟩
  obtain ⟨fp,gp,_⟩ := all a h
  exact ⟨lt_of_le_of_ne fp (fun e => (not_le.mpr sa) (best ⟨h,e.symm⟩)),
    lt_of_le_of_ne gp (fun e => (not_le.mpr az) (least ⟨⟨sa.le,h.2⟩,e.symm⟩))⟩

def VerticalTrace (γ : Circle → ℂ) (ρ : ℂ → ℝ) (b : Bool) (r : ℝ) (f g : ℝ → ℝ) :=
  Continuous f ∧ Continuous g ∧
    ∀ p : PairSpace, Directed b p → run b (γ p.1) = run b (γ p.2) →
      run b (γ p.1) < r → 0 < fy γ ρ p → 0 < fq γ ρ p →
      f (run b (γ p.1)) = fy γ ρ p ∧ g (run b (γ p.1)) = fq γ ρ p

theorem ContactArc.trace (a : ContactArc γ ρ b t u v) (c : Continuous γ)
    (cr : Continuous ρ) (s : SplitSlab γ) (o : OpenSlab ρ) (inj : Function.Injective γ)
    (rsv : Records γ b t u v)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (tr : VerticalTrace γ ρ b r f g) (lt : t ≤ r) :
    ExchangeInterval f g t ∨ ExchangeInterval g f t := by
  obtain ⟨C,_,n,sub,good,⟨p,mp,yp⟩,⟨q,mq,zq⟩⟩ := a.obstructions c cr s o inj rsv bd miss
  let x := fun p : PairSpace => run b (γ p.1)
  have cx : Continuous x := (run_c b).comp (c.comp continuous_fst)
  obtain ⟨cf,cg,tr⟩ := tr
  have ok : closure (VerticalSet γ ρ b t u v) ⊆
      {p | f (x p) = fy γ ρ p ∧ g (x p) = fq γ ρ p} := by
    apply closure_minimal _ ((isClosed_eq (cf.comp cx) (values_c c cr).1).inter
      (isClosed_eq (cg.comp cx) (values_c c cr).2))
    rintro w ⟨d,e,l,_,i,j⟩
    exact tr w d e (l.trans_le lt) i j
  have ft : f (x p) = 0 := (ok (sub mp)).1.trans yp
  have gt : g (x q) = 0 := (ok (sub mq)).2.trans zq
  have mid (w) (m : w ∈ C) : 0 ≤ f (x w) ∧ 0 ≤ g (x w) ∧ 0 < f (x w) + g (x w) := by
    obtain ⟨i,j⟩ := ok (sub m)
    rw [i,j]
    exact (good w m).2.2.2
  rcases le_total (x p) (x q) with h|h
  · left
    refine trim_interval cf cg (good p mp).1 h (good q mq).2.1 ft gt ?_
    intro b hb
    obtain ⟨w,m,rfl⟩ := n.isPreconnected.intermediate_value mp mq cx.continuousOn hb
    exact mid w m
  right
  refine trim_interval cg cf (good q mq).1 h (good p mp).2.1 gt ft ?_
  intro b hb
  obtain ⟨w,m,rfl⟩ := n.isPreconnected.intermediate_value mq mp cx.continuousOn hb
  obtain ⟨a1,a2,a3⟩ := mid w m
  exact ⟨a2,a1,by rwa [add_comm]⟩

theorem BalancedEnd.exchanges (h : BalancedEnd γ ρ b) (c : Continuous γ)
    (inj : Function.Injective γ) (cr : Continuous ρ) (pos : Positive γ ρ)
    (bd : ∀ x, ρ x = 0 ↔ x ∈ range γ) (miss : ¬ Exchange.HasCenteredSquare (range γ))
    (s : SplitSlab γ) (rp : 0 < r) (tr : VerticalTrace γ ρ b r f g) :
    ∀ e : ℝ, 0 < e → ExchangeInterval f g e ∨ ExchangeInterval g f e := by
  intro e ep
  obtain ⟨δ,p,sz⟩ := local_sizes s c inj b
  let t := min δ (min e r)
  have tp : 0 < t := lt_min p (lt_min ep rp)
  obtain ⟨u,v,sv⟩ := pick_records c inj s (sz t tp (min_le_left _ _))
  have a := h.contacts c inj cr pos bd s sv
  have tl := (min_le_right δ (min e r)).trans (min_le_left _ _)
  have ext (f g) (w : ExchangeInterval f g t) : ExchangeInterval f g e := by
    obtain ⟨x,y,a1,a2,a3,z⟩ := w
    exact ⟨x,y,a1,a2,a3.trans tl,z⟩
  exact (a.trace c cr s (open_slab c pos bd s) inj sv bd miss tr
    ((min_le_right _ _).trans (min_le_right _ _))).imp (ext _ _) (ext _ _)
end SquarePeg.ArcReturn
