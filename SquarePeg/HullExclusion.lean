import SquarePeg.HullCoverage
import SquarePeg.HullPeriod

/-!
# Two nonzero missing-side readings cannot persist

The two tests come from the same family and the same collapsing
sequence. Neither boundedness of the real lifts nor a second end
is assumed.
-/
noncomputable section
namespace SquarePeg.Hull
open Set Filter Topology

variable {γ : ℝ → ℂ}

/-- Even the open period cannot consist entirely of interior marks. -/
theorem open_period (cg : Continuous γ) (per : Function.Periodic γ 1)
    (a : ℝ) (bad : ∀ z ∈ Ioo a (a+1), Behind γ univ (γ z)) : False := by
  have p (t : ℝ) : γ (t-1) = γ t := by simpa using (per (t-1)).symm
  apply full_turn (A := a) (m := a) (M := a+1) cg p (by linarith)
  intro z hz _ _ n hn
  obtain ⟨t,_,lt⟩ := bad z hz n hn
  obtain ⟨w,hw,e⟩ := per.exists_mem_Ico zero_lt_one t a
  exact ⟨w,Ico_subset_Icc_self hw,by rwa [← e]⟩

namespace Sweep
variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
  {b c d : T → ℝ} {p : T → ℂ} {f : ℕ → T} {A : ℝ} (s : Sweep γ b c d p)

theorem lower (e : s.Collapse f A) (cg : Continuous γ) (per : Function.Periodic γ 1)
    (x : ∀ t, 1/2 < |s.F.angle t (b t)|) (u : T) : A-1 < b u := by
  by_contra! h
  apply open_period cg per (A-1)
  intro z hz
  obtain ⟨t,_,a⟩ := s.before e cg x (show z < A by linarith [hz.2]) hz.1.ne'
    (h.trans_lt hz.1)
  exact a.mono (subset_univ _)

theorem upper (e : s.Collapse f A) (cg : Continuous γ) (per : Function.Periodic γ 1)
    (y : ∀ t, 1/2 < |s.G.angle t (c t)|) (u : T) : c u < A+1 := by
  by_contra! h
  apply open_period cg per A
  intro z hz
  obtain ⟨t,_,a⟩ := s.after e cg y hz.1 (hz.2.trans_le h)
  exact a.mono (subset_univ _)

/-- One zero-access collapse suffices. Each outside reading would
put the corresponding side of a single lifted interval strictly
behind successively smaller subarcs. -/
theorem exclusion (e : s.Collapse f A) (cg : Continuous γ) (per : Function.Periodic γ 1)
    (inj : ∀ m M, M-m < 1 → InjOn γ (Icc m M))
    (x : ∀ t, 1/2 < |s.F.angle t (b t)|)
    (y : ∀ t, 1/2 < |s.G.angle t (c t)|) : False := by
  have lo : BddBelow (range b) := by
    refine ⟨A-1,?_⟩
    rintro _ ⟨u,rfl⟩
    exact (s.lower e cg per x u).le
  have hi : BddAbove (range c) := by
    refine ⟨A+1,?_⟩
    rintro _ ⟨u,rfl⟩
    exact (s.upper e cg per y u).le
  let m := ⨅ t, b t
  let M := ⨆ t, c t
  haveI : Nonempty T := ⟨f 0⟩
  have l (t : T) : m ≤ b t := ciInf_le lo t
  have h (t : T) : c t ≤ M := le_ciSup hi t
  have lt : m < M := (l (f 0)).trans_lt ((s.bc _).trans_le (h _))
  have cut : A ∈ Icc m M :=
    ⟨ge_of_tendsto e.atB (Eventually.of_forall (fun j => l (f j))),
      le_of_tendsto e.atC (Eventually.of_forall (fun j => h (f j)))⟩
  apply incompatible cg (fun t => by simpa using (per (t-1)).symm) (inj m M) lt cut
  · intro z hz ne
    obtain ⟨_,⟨u,rfl⟩,_,hu⟩ := (isGLB_ciInf lo).exists_between hz.1
    obtain ⟨t,ht,bh⟩ := s.before e cg x hz.2 ne hu
    exact bh.mono (Icc_subset_Icc ht.le (h t))
  intro z hz
  obtain ⟨_,⟨u,rfl⟩,hu,_⟩ := (isLUB_ciSup hi).exists_between hz.2
  obtain ⟨t,ht,bh⟩ := s.after e cg y hz.1 hu
  exact bh.mono (Icc_subset_Icc (l t) ht.le)

end Sweep
end SquarePeg.Hull
