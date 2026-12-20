import SquarePeg.ClipNarrow

/-!
# Both full-strip tests on one family

Reversal is an involution of the parameter pairs. It exchanges
the two choices of center without changing the physical triangle.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Run Test Exchange Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} {b x y L : ℝ} {K S : Set Plane} {p q : Plane}

structure Full (a : Sectors γ) (b x y L : ℝ) (K : Set Plane) : Prop extends Whole a b x y L K where
  common : ∃ p q,
    Carrier γ a.ρ (pred γ) (origin a) (charge a) (group a) p q (band b) K ∧
    Carrier (backward γ) a.ρ (pred γ ∘ rev) (opposite a)
      (complement a ∘ rev) ((-group a) ∘ rev) (rev p) (rev q) (band b) (rev ⁻¹' K)

theorem Short.full (s : Short a b) (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (f : Floor a L) (l : Outside (r a) (band b) p x) (u : Outside (r a) (band b) q y)
    (link : Links (r a) (band 1) p q)
    (hp : 1/2 < Test.G.level a p) (hq : Test.G.level a q < 1/2) :
    ∃ K, Full a b x y L K := by
  have m : p ∈ band b := by obtain ⟨_,w,_,e,_⟩ := l; exact w e
  have n : q ∈ band b := by obtain ⟨_,w,_,e,_⟩ := u; exact w e
  obtain ⟨K,d,first,last⟩ := s.sustained h miss link m n hp hq
  have second := last.mirror
  have ml := link.mirror
  rw [rev_band,rev_band] at second
  rw [rev_band] at ml
  have label (z) (m : z ∈ K) : group a z = 1 := if_pos (d.label _ m)
  refine ⟨K,⟨d.chain,d.sub,d.label,d.side,visits h l u (d.sweeps s h f),
    s.left_scales h l u d.left,s.right_scales h l u d.right,s,p,q,l,u,d⟩,
    p,q,⟨first_scan h,s.strip,first,link,?_,s.first_edges h l u⟩,
    ⟨second_scan h,s.strip,second,ml,?_,s.second_edges h l u⟩⟩
  · exact fun z t => ⟨(d.sub t).1,(d.sub t).2,by rw [label z t]; norm_num⟩
  intro z t
  have j := d.sub (show rev z ∈ K from t)
  exact ⟨by simpa using in_rev j.1,j.2,by simp [label _ t]⟩

theorem Projected.full (P : Projected a S) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ)) (s : Short a b) (f : Floor a L)
    {z v : ℕ → Plane} (m : ∀ n, z n ∈ S) (l : Tendsto z atTop (𝓝 (x,x)))
    (m' : ∀ n, v n ∈ S) (l' : Tendsto v atTop (𝓝 (y,y)))
    (u : ∀ᶠ n in atTop, 1/2 < Test.G.level a (z n))
    (d : ∀ᶠ n in atTop, Test.G.level a (v n) < 1/2) :
    ∃ K, Full a b x y L K := by
  have s1 : b ≤ 1 := s.small.trans (by norm_num)
  obtain ⟨p,sp,hp,a₀⟩ := P.end_on h miss s.size s1 m l
    (F := fun p => 1/2 < Test.G.level a p) u
  obtain ⟨q,sq,hq,a₁⟩ := P.end_on h miss s.size s1 m' l'
    (F := fun q => Test.G.level a q < 1/2) d
  exact s.full h miss f a₀ a₁ (links (band_open _) (a.cr.comp (pred_cont h.cont))
    sp sq P.strip P.conn P.neg) hp hq

end SquarePeg.SidePasting.Diagonal
