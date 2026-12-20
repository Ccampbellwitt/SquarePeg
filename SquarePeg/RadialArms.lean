import SquarePeg.RadialMarks

/-! An outer mark closer than a corresponding far mark would put
both endpoints strictly behind their intervening arc at one real tip. -/
noncomputable section
namespace SquarePeg.RadialWord
open Axial Hull Set Filter Topology Zone

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
  {γ : ℝ → ℂ} {s : Cut γ T} {m n : Mark T}

theorem On.no_left (p : On s m) (q : On s n) (lt : Before m n)
    (u : m.zone = U) (v : n.zone = A) : False := by
  have l := p.first u
  have r := q.early (Or.inr v)
  have h (o : T) : Behind γ (Icc (m.pos o) (s.x o)) (s.g.P o) :=
    (s.first o).mono (Icc_subset_Icc (l o).2.le le_rfl)
  have f (o : T) : n.pos o ∈ Icc (m.pos o) (s.x o) :=
    ⟨((l o).2.trans (r o).1).le,(r o).2.le⟩
  have b : Outer γ m.pos s.x := ⟨s.g.cg,s.g.per,s.g.inj,p.cont,s.mid.cont,
    fun o => (l o).2.trans_le (s.mid.mem o).1,
    fun o => p.inner q lt o (h o) (f o),
    fun o => q.central (.inl v) o (h o) (f o)⟩
  exact b.no_common (tendsto_of_tendsto_of_tendsto_of_le_of_le s.leftD s.g.left
    (fun j => (l (s.g.seq j)).1.le) (fun j => (l (s.g.seq j)).2.le)) s.mid.limit

theorem On.no_right (p : On s m) (q : On s n) (lt : Before m n)
    (u : m.zone = V) (v : n.zone = Zone.T) : False := by
  have l := p.last u
  have r := q.late (Or.inr v)
  have h (o : T) : Behind γ (Icc (s.x o) (m.pos o)) (s.g.P o) :=
    (s.last o).mono (Icc_subset_Icc le_rfl (l o).1.le)
  have f (o : T) : n.pos o ∈ Icc (s.x o) (m.pos o) :=
    ⟨(r o).1.le,((r o).2.trans (l o).1).le⟩
  have b : Outer γ s.x m.pos := ⟨s.g.cg,s.g.per,s.g.inj,s.mid.cont,p.cont,
    fun o => (s.mid.mem o).2.trans_lt (l o).1,
    fun o => q.central (.inr v) o (h o) (f o),
    fun o => p.inner q lt o (h o) (f o)⟩
  have a : Tendsto (s.x ∘ s.seq) atTop (𝓝 s.g.tip) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le s.rightB s.rightC
      (fun j => (s.mid.mem (s.seq j)).1) (fun j => (s.mid.mem (s.seq j)).2)
  exact b.no_common a (tendsto_of_tendsto_of_tendsto_of_le_of_le s.rightC s.rightD
    (fun j => (l (s.seq j)).1.le) (fun j => (l (s.seq j)).2.le))

end SquarePeg.RadialWord
