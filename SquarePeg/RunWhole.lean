import SquarePeg.RunSweep

/-!
# One family with visits at both ends and exact radii from both directions

The initial pair of real limits can be distinct. The final compact
sets depend on the comparison, but lie inside a single connected
union independent of the comparison and the target radius.
-/
noncomputable section
namespace SquarePeg.SidePasting.Diagonal
open Set Run Test Exchange Filter Topology

variable {γ : ℝ → ℂ} {a : Sectors γ} {b x y L : ℝ} {K S : Set Plane} {p q : Plane}

def Visits (a : Sectors γ) (x y L : ℝ) (K : Set Plane) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ U ∈ 𝓝 (x,x), ∀ V ∈ 𝓝 (y,y),
    ∃ u ∈ U, ∃ v ∈ V, ∃ M ⊆ K, Test.G.Track a u v δ L M

theorem nearby (h : Calibrated a) (l : Outside (r a) (band b) p x)
    {t : ℝ} (ht : 0 < t) {U : Set Plane} (hu : U ∈ 𝓝 (x,x)) :
    ∃ u ∈ U, u ∈ band t ∧ Links (r a) (band b) p u := by
  obtain ⟨S,s,c,m,g,n⟩ := l
  have e : ∀ᶠ u : Plane in 𝓝 (x,x), u.2-u.1 < t :=
    ((continuous_snd.sub continuous_fst).continuousAt).eventually
      (gt_mem_nhds (by simpa using ht))
  obtain ⟨u,⟨w,f⟩,k⟩ := mem_closure_iff_nhds.mp g _ (inter_mem hu e)
  exact ⟨u,w,⟨(s k).1,f⟩,links (band_open _) (a.cr.comp (pred_cont h.cont)) m k s c n⟩

theorem visits (h : Calibrated a) (l : Outside (r a) (band b) p x)
    (u : Outside (r a) (band b) q y) (w : Sweeps a b L p q K) : Visits a x y L K := by
  intro δ d e U m V n
  obtain ⟨t,ht,f⟩ := w δ d e
  obtain ⟨i,im,it,l₁⟩ := nearby h l ht m
  obtain ⟨j,jn,jt,l₂⟩ := nearby h u ht n
  exact ⟨i,im,j,jn,f i j l₁ l₂ it jt⟩

structure Whole (a : Sectors γ) (b x y L : ℝ) (K : Set Plane) : Prop where
  chain : Exhausted K
  sub : K ⊆ hits a
  label : ∀ z ∈ K, Test.G.inside a z = 0 ∧ 0 < Test.G.span a z
  side : (∀ z ∈ K, a.ρ (atPair γ Test.G.W z) < 0) ∨
    (∀ z ∈ K, 0 < a.ρ (atPair γ Test.G.W z))
  sweep : Visits a x y L K
  earlier : LeftScales a b K
  later : RightScales a b K
  witnesses : Short a b ∧ ∃ p q, Outside (r a) (band b) p x ∧
    Outside (r a) (band b) q y ∧ Crosses a b p q K

theorem Short.whole (s : Short a b) (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (f : Floor a L) (l : Outside (r a) (band b) p x) (u : Outside (r a) (band b) q y)
    (link : Links (r a) (band 1) p q)
    (hp : 1/2 < Test.G.level a p) (hq : Test.G.level a q < 1/2) :
    ∃ K, Whole a b x y L K := by
  have m : p ∈ band b := by obtain ⟨_,w,_,e,_⟩ := l; exact w e
  have n : q ∈ band b := by obtain ⟨_,w,_,e,_⟩ := u; exact w e
  obtain ⟨K,d⟩ := s.crosses h miss link m n hp hq
  exact ⟨K,d.chain,d.sub,d.label,d.side,visits h l u (d.sweeps s h f),
    s.left_scales h l u d.left,s.right_scales h l u d.right,s,p,q,l,u,d⟩

theorem Projected.whole (P : Projected a S) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ)) (s : Short a b) (f : Floor a L)
    {z v : ℕ → Plane} (m : ∀ n, z n ∈ S) (l : Tendsto z atTop (𝓝 (x,x)))
    (m' : ∀ n, v n ∈ S) (l' : Tendsto v atTop (𝓝 (y,y)))
    (u : ∀ᶠ n in atTop, 1/2 < Test.G.level a (z n))
    (d : ∀ᶠ n in atTop, Test.G.level a (v n) < 1/2) :
    ∃ K, Whole a b x y L K := by
  have s1 : b ≤ 1 := s.small.trans (by norm_num)
  obtain ⟨p,sp,hp,a₀⟩ := P.end_on h miss s.size s1 m l
    (F := fun p => 1/2 < Test.G.level a p) u
  obtain ⟨q,sq,hq,a₁⟩ := P.end_on h miss s.size s1 m' l'
    (F := fun q => Test.G.level a q < 1/2) d
  exact s.whole h miss f a₀ a₁ (links (band_open _) (a.cr.comp (pred_cont h.cont))
    sp sq P.strip P.conn P.neg) hp hq

end SquarePeg.SidePasting.Diagonal
