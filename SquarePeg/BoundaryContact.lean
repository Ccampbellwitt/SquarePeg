import SquarePeg.RootProjection

/-! # Interpolation to a prescribed side of a boundary

A constant region of W could contain many points of the target level.
Use distance to the chosen open component to retain its actual boundary.
-/
namespace SquarePeg.Exchange
open Set Metric
open scoped unitInterval

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  [CompactSpace X] [ConnectedSpace X]

/-- A compact connected family over every interpolated pair, hitting the
specified endpoint value in the closure of the given set. -/
theorem boundary_contact {U : Set Y} {W : Y → ℝ} (hw : Continuous W)
    (inside : ∀ y ∈ U, W y ∈ Ioo (0:ℝ) 1)
    (outside : ∀ y ∉ U, W y = 0 ∨ W y = 1)
    (c : ℝ) (hc : c = 0 ∨ c = 1)
    (P : X × I → Y) (hp : Continuous P)
    (start : ∀ x, P (x,0) ∉ closure U ∧ W (P (x,0)) = c)
    (stop : ∀ x, P (x,1) ∈ U) :
    ∃ S : Set (X × I), IsCompact S ∧ IsConnected S ∧
      (∀ x, ∃ t, (x,t) ∈ S) ∧
      ∀ p ∈ S, 0 < p.2 ∧ p.2 < 1 ∧ P p ∈ frontier U ∧ W (P p) = c := by
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  have hu : U.Nonempty := ⟨_,stop a⟩
  have ne (x) (h : x ∈ U) : W x ≠ c := by
    rcases hc with rfl | rfl
    · exact (inside x h).1.ne'
    · exact (inside x h).2.ne
  let F := fun x => |W x - c| - min (1/2) (infDist x U)
  have hf : Continuous F := (hw.sub continuous_const).abs.sub
    (continuous_const.min (continuous_infDist_pt U))
  have lo (x) : F (P (x,0)) < 0 := by
    unfold F
    rw [(start x).2,sub_self,abs_zero]
    exact sub_neg.mpr (lt_min (by norm_num)
      ((infDist_pos_iff_notMem_closure hu).mp (start x).1))
  have hi (x) : 0 < F (P (x,1)) := by
    unfold F
    rw [infDist_zero_of_mem (stop x),min_eq_right (by norm_num : (0:ℝ) ≤ 1/2),sub_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr (ne _ (stop x)))
  obtain ⟨S,hs,conn,hz,hit⟩ := root_projection (F ∘ P) (hf.comp hp)
    (fun x => (lo x).le) (fun x => (hi x).le)
  refine ⟨S,hs,conn,hit,?_⟩
  rintro ⟨x,t⟩ h
  have zero : F (P (x,t)) = 0 := hz _ h
  have eq := sub_eq_zero.mp zero
  have small : |W (P (x,t)) - c| ≤ 1/2 := eq.le.trans (min_le_left _ _)
  have close : P (x,t) ∈ closure U := by
    by_contra hn
    have pos := lt_min (by norm_num : (0:ℝ) < 1/2)
      ((infDist_pos_iff_notMem_closure hu).mp hn)
    have hn' : P (x,t) ∉ U := fun h => hn (subset_closure h)
    rcases outside _ hn' with e | e <;> rcases hc with rfl | rfl <;>
      rw [e] at eq small <;> norm_num at eq small <;> linarith
  have val : W (P (x,t)) = c := by
    rw [(mem_closure_iff_infDist_zero hu).mp close,
      min_eq_right (by norm_num : (0:ℝ) ≤ 1/2)] at eq
    exact sub_eq_zero.mp (abs_eq_zero.mp eq)
  refine ⟨unitInterval.pos_iff_ne_zero.mpr ?_,unitInterval.lt_one_iff_ne_one.mpr ?_,
    ⟨close,fun h' => ne _ (interior_subset h') val⟩,val⟩
  · intro e
    exact (lo x).ne (e ▸ zero)
  · intro e
    exact (hi x).ne' (e ▸ zero)

end SquarePeg.Exchange
