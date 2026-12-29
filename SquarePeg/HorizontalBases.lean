import SquarePeg.LevelContacts

/-! Positive-size horizontal bases on the original two arcs. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

def readings (ρ : ℂ → ℝ) (B U : I → ℂ) (p : Box) := probe ρ (B p.2) (U p.1)
def level (B U : I → ℂ) (p : Box) := (B p.2).im - (U p.1).im

structure Sweep (G : Set ℂ) (ρ : ℂ → ℝ) (B U : I → ℂ) (δ : ℝ) : Prop where
  cont : Continuous ρ
  zero : ∀ z, ρ z = 0 ↔ z ∈ G
  left : ∀ z, ρ z ≤ z.re
  cu : Continuous U
  cb : Continuous B
  hu : ∀ u, U u ∈ G
  hb : ∀ v, B v ∈ G
  pos : 0 < δ
  sep : ∀ u v, δ ≤ ‖U u - B v‖
  base : (B 0).re = 0
  jump : Changes (fun u => bearing (probe ρ (B 0) (U u))) 0 1
  ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Clear (readings ρ B U (u,v)) (level B U (u,v))
  finish : ∀ u : I, Clear (readings ρ B U (u,1)) (level B U (u,1))

variable {G : Set ℂ} {ρ : ℂ → ℝ} {U B : I → ℂ} {δ : ℝ}

theorem Sweep.initial (s : Sweep G ρ B U δ) (u : I) :
    (readings ρ B U (u,0)).re ≤ level B U (u,0) := by
  unfold readings level
  rw [(probe_coords _ _ _).1]
  refine (s.left _).trans (le_of_eq ?_)
  simp [first,s.base]

def AboveSquare (G : Set ℂ) (B U : I → ℂ) (δ : ℝ) : Prop :=
  HasCenteredSquare G ∧ ∃ u v, 0 ≤ level B U (u,v) ∧ δ ≤ ‖U u - B v‖ ∧
    B v ∈ G ∧ U u ∈ G ∧ first (B v) (U u) ∈ G ∧ second (B v) (U u) ∈ G

theorem Sweep.locate (s : Sweep G ρ B U δ)
    (h : ∃ p, 0 ≤ level B U p ∧ readings ρ B U p = 0) :
    AboveSquare G B U δ := by
  obtain ⟨⟨u,v⟩,l,e⟩ := h
  change probe ρ (B v) (U u) = 0 at e
  obtain ⟨p,q⟩ := probe_coords ρ (B v) (U u)
  rw [e,Complex.zero_re] at p
  rw [e,Complex.zero_im] at q
  have hp := (s.zero _).mp p.symm
  have hq := (s.zero _).mp q.symm
  have loc : Located G B U δ := ⟨u,v,s.hb v,s.hu u,hp,hq,s.sep u v⟩
  exact ⟨loc.square s.pos,u,v,l,s.sep u v,s.hb v,s.hu u,hp,hq⟩

theorem Sweep.horizontal (s : Sweep G ρ B U δ) :
    AboveSquare G B U δ ∨ ∃ S : Set Box, IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, (B p.2).im = (U p.1).im ∧ δ ≤ ‖U p.1 - B p.2‖ ∧
        0 ≤ ρ (first (B p.2) (U p.1)) ∧ 0 ≤ ρ (second (B p.2) (U p.1))) ∧
      (∃ p ∈ S, second (B p.2) (U p.1) ∈ G) ∧ (∃ p ∈ S, first (B p.2) (U p.1) ∈ G) := by
  have cu := s.cu
  have cb := s.cb
  have cr := s.cont
  rcases spanning (readings ρ B U) (level B U) (by unfold readings probe; fun_prop)
    (by unfold level; fun_prop) s.jump s.initial s.ends s.finish with h|⟨S,hs,c,t,⟨p,hp,i⟩,⟨q,hq,r⟩⟩
  · exact .inl (s.locate h)
  refine .inr ⟨S,c,t,?_,⟨p,hp,?_⟩,⟨q,hq,?_⟩⟩
  · intro w hw
    obtain ⟨h,a,b⟩ := hs hw
    obtain ⟨e,f⟩ := probe_coords ρ (B w.2) (U w.1)
    exact ⟨sub_eq_zero.mp h,s.sep _ _,e ▸ a,f ▸ b⟩
  · exact (s.zero _).mp ((probe_coords ρ (B p.2) (U p.1)).2.symm.trans i)
  · exact (s.zero _).mp ((probe_coords ρ (B q.2) (U q.1)).1.symm.trans r)

theorem Sweep.ratio (s : Sweep G ρ B U δ) (k : Box → ℝ) (ck : Continuous k)
    (pk : ∀ p, 0 < k p) :
    AboveSquare G B U δ ∨
    ∃ S ⊆ Track (readings ρ B U) (level B U) k, IsCompact S ∧ IsConnected S ∧
      (∃ p ∈ S, level B U p = 0) ∧ (∃ p ∈ S, p.2 = 0) := by
  have cu := s.cu
  have cb := s.cb
  have cr := s.cont
  exact (carry (readings ρ B U) (level B U) k (by unfold readings probe; fun_prop)
    (by unfold level; fun_prop) ck pk s.jump s.initial s.ends s.finish).imp_left s.locate

end SquarePeg.GapDeformation
