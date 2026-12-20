import SquarePeg.RunBranches
import SquarePeg.RunLocalZero

/-!
# Two persistent short branches in one full component

Each branch can be chosen to meet the closure of the original
exhaustion on any one prescribed compact comparison. Neither the
whole component nor the union with the branches is assumed to
have a compact connected exhaustion.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Test Run Exchange

variable {γ : ℝ → ℂ} {a : Sectors γ} {K F S : Set Plane} {p q : Plane}
    {b x y L : ℝ}

structure Arms (a : Sectors γ) (b : ℝ) (p q : Plane) (K F : Set Plane) : Prop where
  core : K ⊆ F
  connected : IsConnected F
  sub : F ⊆ hits a
  label : ∀ z ∈ F, Test.G.inside a z = 0 ∧ 0 < Test.G.span a z ∧
    Test.GV.inside a z = 0 ∧
      a.k.χ (pred γ z) (γ z.2) - a.k.χ (pred γ z) (γ z.1) = 1/4
  side : (∀ z ∈ F, a.ρ (atPair γ Test.G.W z) < 0) ∨
    (∀ z ∈ F, 0 < a.ρ (atPair γ Test.G.W z))
  branches : ∀ S ⊆ band b, IsCompact S → IsPreconnected S → p ∈ S → q ∈ S →
    (∃ E ⊆ F, Branch (r a) (charge a) p q (band b) E ∧
      (E ∩ (closure K ∩ S)).Nonempty ∧ (∀ z ∈ E, 3/4 < Test.G.span a z) ∧
      LeftScales a b E) ∧
    (∃ D ⊆ F, Branch (r a) (complement a) p q (band b) D ∧
      (D ∩ (closure K ∩ S)).Nonempty ∧ (∀ z ∈ D, Test.G.span a z < 1/4) ∧
      RightScales a b D)

theorem Crosses.arms (d : Crosses a b p q K) (s : Short a b) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ))
    (l : Outside (r a) (band b) p x) (u : Outside (r a) (band b) q y)
    (w : Visits a x y L K) : ∃ F, Arms a b p q K F := by
  obtain ⟨z,m⟩ := d.chain.1.nonempty
  let F := connectedComponentIn (hits a) z
  have sub : F ⊆ hits a := connectedComponentIn_subset _ _
  have core : K ⊆ F := d.chain.1.2.subset_connectedComponentIn m d.sub
  have conn : IsConnected F := ⟨⟨z,core m⟩,isPreconnected_connectedComponentIn⟩
  have label (t) (e : t ∈ F) : Test.G.inside a t = 0 ∧ 0 < Test.G.span a t := by
    have g := conn.2.constant ((group_cont h).mono sub) e (core m)
    unfold group at g
    rw [if_pos (d.label _ m)] at g
    split at g
    · assumption
    norm_num at g
  have idx := both_zero h conn sub label (by
    intro ε e
    obtain ⟨t,l,r⟩ := exists_between (max_lt (show (0:ℝ)<1 by norm_num) (sub_lt_self _ e))
    obtain ⟨z,m,f⟩ := w.spans (show t ∈ Ioo 0 1 from ⟨(max_lt_iff.mp l).1,r⟩)
    exact ⟨z,core m,by rw [f]; exact (max_lt_iff.mp l).2⟩)
  refine ⟨F,core,conn,sub,fun t e => ⟨(label t e).1,(label t e).2,idx t e⟩,?_,?_⟩
  · apply fixed_sign conn (a.cr.comp (Test.G.continuous h.cont).2.2.2).continuousOn
    intro v e k
    exact miss (Test.G.square (mem_range_self _) (mem_range_self _)
      (h.ne (sub e).1.1 (sub e).1.2) ((a.boundary _).mp (sub e).2)
      ((a.boundary _).mp k))
  intro S st c t mp mq
  have inc {j : Plane → ℤ} {D : Set Plane} (b' : Branch (r a) j p q (band b) D)
      (k : (D ∩ (closure K ∩ S)).Nonempty) : D ⊆ F := by
    have conn' := Run.attach d.chain.1 b'.chain.1
      (k.mono (inter_subset_inter_right _ inter_subset_left))
    have a' : D ⊆ hits a := fun v e => ⟨s.strip (b'.sub v e).1,(b'.sub v e).2.1⟩
    exact subset_union_right.trans
      (conn'.2.subset_connectedComponentIn (.inl m) (union_subset d.sub a'))
  have cr : Continuous (r a) := a.cr.comp (pred_cont h.cont)
  obtain ⟨cn,cp⟩ := s.bits h
  obtain ⟨E,f,k⟩ := d.left.branch (band_open _) (band_convex _) cr
    (Run.charge_cont cn cp) st c t mp mq
  obtain ⟨D,g,e⟩ := d.right.branch (band_open _) (band_convex _) cr
    (s.complementary h) st c t mp mq
  refine ⟨⟨E,inc f k,f,k,?_,s.left_scales h l u f.cap⟩,
    D,inc g e,g,e,?_,s.right_scales h l u g.cap⟩
  · intro v r
    obtain ⟨t,n,j⟩ := f.sub v r
    exact (s.selected h t n j).2
  intro v r
  obtain ⟨t,n,j⟩ := g.sub v r
  exact (s.late h t n j).2.2

theorem Whole.arms (w : Whole a b x y L K) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ)) :
    ∃ p q F, Outside (r a) (band b) p x ∧ Outside (r a) (band b) q y ∧
      Arms a b p q K F := by
  obtain ⟨s,p,q,l,u,d⟩ := w.witnesses
  obtain ⟨F,f⟩ := d.arms s h miss l u w.sweep
  exact ⟨p,q,F,l,u,f⟩

end SquarePeg.SidePasting.Diagonal
