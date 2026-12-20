import SquarePeg.TransportJoined
import SquarePeg.TransportCount

/-! Exact coverage of a closed interval by one protected child family. -/
noncomputable section
namespace SquarePeg.Transport
open Set Real SidePasting Mirror AlignedIncidence
open scoped unitInterval

variable {γ : ℝ → ℂ} {a : Sectors γ} {d z : ℝ}

open Exchange

/-- One component in the actual chord strip, with no separate mark selection. -/
structure Protected (j : Test) (a : Sectors γ) (K : Set Plane) : Prop where
  compact : IsCompact K
  connected : IsConnected K
  actual : K ⊆ live j γ
  side : (∀ x ∈ K, a.ρ (companion j γ x) < 0) ∨ (∀ x ∈ K, 0 < a.ρ (companion j γ x))
  order : (∀ x ∈ K, reading j a x < leg j x) ∨ (∀ x ∈ K, leg j x < reading j a x)
  scale : ∃ ε > 0, ∀ x ∈ K, ε ≤ dist (γ x.1) (γ x.2)

def Covers (j : Test) (a : Sectors γ) (p q : Plane) (l u : ℝ) (K : Set Plane) :=
  Protected j a K ∧
  (∃ x ∈ Ioo (0:I) 1, Path.segment p q x ∈ K ∧ reading j a (Path.segment p q x) < l) ∧
  (∃ x ∈ Ioo (0:I) 1, Path.segment p q x ∈ K ∧ u < reading j a (Path.segment p q x)) ∧
  Icc l u ⊆ reading j a '' K

variable {p q : Plane} {S K : Set Plane} {j : Test} {l u : ℝ}

theorem reaches (h : Calibrated a) (g : Covers j a p q l u K) (mz : z ∈ Icc l u) :
    ∃ x ∈ K, reading j a x = z ∧ prediction j γ x = γ z := by
  obtain ⟨x,m,rfl⟩ := g.2.2.2 mz
  exact ⟨x,m,rfl,(read j h (g.1.actual m)).2.1⟩

theorem Joined.from_bracket (t : Joined j a p q d S) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ))
    (m : z ∈ Icc l u)
    (clear : ∀ x, ∀ y ∈ Icc l u, probe j γ p q x ≠ γ y)
    (k : IsCompact K) (b : IsConnected K) (i : K ⊆ live j γ)
    {x y : I} (hx : Path.segment p q x ∈ K) (lx : reading j a (Path.segment p q x) < z)
    (hy : Path.segment p q y ∈ K) (uy : z < reading j a (Path.segment p q y)) :
    Covers j a p q l u K := by
  have e {s : I} (hs : Path.segment p q s ∈ K) :
      s ∈ Ioo (0:I) 1 ∧ reading j a (Path.segment p q s) ∉ Icc l u := by
    refine ⟨t.interior ((a.boundary _).mpr (i hs).2),fun bad => ?_⟩
    exact clear s _ bad (read j h (i hs)).2.1
  have xl : reading j a (Path.segment p q x) < l :=
    lt_of_not_ge fun g => (e hx).2 ⟨g,lx.le.trans m.2⟩
  have yu : u < reading j a (Path.segment p q y) :=
    lt_of_not_ge fun g => (e hy).2 ⟨m.1.trans uy.le,g⟩
  refine ⟨⟨k,b,i,side j h miss b i,order j h b i,protected_size j h k b.nonempty i⟩,
    ⟨x,(e hx).1,hx,xl⟩,⟨y,(e hy).1,hy,yu⟩,?_⟩
  exact (Icc_subset_Icc xl.le yu.le).trans
    (b.isPreconnected.intermediate_value hx hy ((continuous_read j h).mono i))

theorem Joined.cover (t : Joined j a p q d S) (h : Calibrated a)
    (miss : ¬ HasCenteredSquare (range γ))
    (m : z ∈ Icc l u) (mz : z ∈ Ioo d (d+1))
    (clear : ∀ x, ∀ y ∈ Icc l u, probe j γ p q x ≠ γ y)
    (n : score a (probe j γ p q) z ≠ score a (probe j γ p q) d) :
    ∃ K, Covers j a p q l u K := by
  let r := fun v => -a.ρ (prediction j γ v)
  have c : Continuous r := (a.cr.comp (j.continuous h.cont).2.2.1).neg
  have ct := charged h (probe_cont j h p q) (t.nontrivial h)
    (fun x => clear x z m) t.initial t.final mz n (t.bottom h)
  obtain ⟨K,k,b,sub,f,⟨x,hx,lx⟩,⟨y,hy,uy⟩⟩ :=
    carry c t.connected t.ordered (fun v a => neg_neg_of_pos (t.pos v a)) t.left t.right ct
  have i : K ⊆ live j γ := fun v hv =>
    ⟨sub hv,(a.boundary _).mp (neg_eq_zero.mp (f v hv))⟩
  exact ⟨K,t.from_bracket h miss m clear k b i hx lx hy uy⟩

end SquarePeg.Transport
