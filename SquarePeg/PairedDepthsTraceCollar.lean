import SquarePeg.PairedDepthsTrace

/-! # Conservation inside a single grid component -/

noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths.Lattice
open Filter Topology Set

variable {U m f : Vec → ℝ} {D : Vec → Vec} {c : ℝ}

theorem step_height {k : ℕ → ℕ} (h : ∀ᶠ n in fine, k n < n) :
    ∃ y ∈ Icc (0:ℝ) 1, Tendsto (fun n => (k n:ℝ)/n) fine (𝓝 y) ∧
      Tendsto (fun n => ((k n+1:ℕ):ℝ)/n) fine (𝓝 y) := by
  have le : ∀ᶠ n : ℕ in fine, ((k n:ℝ)/n) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [fine_pos,h] with n hn hk
    exact ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hk.le)⟩
  obtain ⟨y,hy,t⟩ := fine_limit isCompact_Icc le
  refine ⟨y,hy,t,?_⟩
  simpa only [Nat.cast_add,Nat.cast_one,add_div,add_zero] using t.add (mesh_zero 1)

theorem fine_trace_collar (reg : RegularBox U D) (sel : Selected D m)
    (sep : SeparatesLevel U D m f c) (q : ℕ → Node) :
    ∀ᶠ n in fine, ∀ k : ℕ, k < n →
      Collar U n (k/n : ℝ) (((k+1:ℕ):ℝ)/n)
        (traceSet U m f c q n k) (traceSet U m f c q n (k+1)) := by
  unfold Collar
  apply fine_all
  intro k
  apply fine_imp
  intro hk
  obtain ⟨y,hy,ts,tt⟩ := step_height hk
  apply fine_all
  intro v
  apply fine_all
  intro a
  apply fine_all
  intro b
  apply fine_imp
  intro hv
  have vb := hv.mono fun _ h => (mem_wall.mp h).1
  obtain ⟨x,hx,tv⟩ := sample_limit vb
  apply fine_imp
  intro hb
  apply fine_imp
  intro na
  apply fine_imp
  intro nb
  apply fine_imp
  intro pos
  apply fine_imp
  intro neg
  have ta := near_limit (b := a) (d := 2) tv na
  have tb := near_limit (b := b) (d := 2) tv nb
  have h := change_mem hx 0 hy
  have l := hk.mono fun _ z => z.le
  have r := hk.mono fun _ z => Nat.succ_le_of_lt z
  have cross : 0 ≤ m (change x 0 y) ∧ ¬ Tangent D (change x 0 y) := by
    rcases Ultrafilter.eventually_or.mp pos with p|p <;>
      rcases Ultrafilter.eventually_or.mp neg with z|z
    · exact trace_crossing reg sel sep h (lift_limit ta ts) (lift_limit tb ts) p z hb l
    · exact trace_crossing reg sel sep h (lift_limit ta ts) (lift_limit tb tt) p z hb r
    · exact trace_crossing reg sel sep h (lift_limit ta tt) (lift_limit tb ts) p z hb l
    · exact trace_crossing reg sel sep h (lift_limit ta tt) (lift_limit tb tt) p z hb r
  obtain ⟨i,d,i0,up,mid⟩ := tangent_step sel h cross.1 cross.2
  simp only [change,if_neg i0] at mid
  filter_upwards [fine_room vb tv mid up.unit,layer_rising reg tv ts i0 up,
    layer_rising reg tv tt i0 up] with n room p z
  exact ⟨i,d,i0,up.unit,room,p,z⟩


theorem fine_trace_sum (reg : RegularBox U D) (sel : Selected D m)
    (sep : SeparatesLevel U D m f c) (q : ℕ → Node) :
    ∀ᶠ n in fine, ∀ r, Set.InjOn r ↑(box n) → Refines (box n) (U ∘ sample n) r →
      (∑ v ∈ mask n 1 m ∩ basin (high U n c) (q n), count (face n) r v) = 0 := by
  filter_upwards [fine_pos,fine_trace_collar reg sel sep q] with n hn h
  have zero := discrete_transport hn (traceSet U m f c q n)
    (fun _ => Finset.filter_subset _ _)
    (SeparatesLevel.patch_bottom sel hn _) h
  unfold traceSet at zero
  rwa [sep.patch_top hn] at zero

end SquarePeg.ArcReturn.PairedDepths.Lattice
end
