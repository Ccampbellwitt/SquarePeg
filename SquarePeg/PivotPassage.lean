import SquarePeg.LiftedRise

/-! # Passing both pivot contacts
The angular comparisons are in degrees. The lifted Jordan-domain separation
and degree calculation are paper inputs. -/
noncomputable section
namespace SquarePeg.PivotPassage
open Set Real

theorem resolve {A B C Q : ℂ} (h : C-A = Complex.I*(B-A))
    (e : Q = B+(C-A)) :
    C = (1+Complex.I)*Q-Complex.I*B ∧ B = (1-Complex.I)*Q+Complex.I*C := by
  have k := (LiftedRise.predicted h e).2
  have sq := Complex.I_sq
  constructor
  · linear_combination -((1+Complex.I)/2)*k + ((C-B)/2)*sq
  · linear_combination -((1-Complex.I)/2)*k + ((B-C)/2)*sq

theorem anchor_face {A B C Q : ℂ} {t : ℝ}
    (h : C-A = Complex.I*(B-A)) (e : Q = B+(C-A))
    (cut : B = t*(-1+Complex.I)*Q) : C = (1+t:ℂ)*(1+Complex.I)*Q := by
  rw [(resolve h e).1,cut]
  linear_combination -(t:ℂ)*Q*Complex.I_sq

theorem other_face {A B C Q : ℂ} {t : ℝ}
    (h : C-A = Complex.I*(B-A)) (e : Q = B+(C-A))
    (cut : C = -t*(1+Complex.I)*Q) : B = (1+t:ℂ)*(1-Complex.I)*Q := by
  rw [(resolve h e).2,cut]
  linear_combination -(t:ℂ)*Q*Complex.I_sq

theorem norm_pos_ray (Q : ℂ) : ‖(1+Complex.I)*Q‖ = Real.sqrt 2 * ‖Q‖ := by
  have e : ‖(1:ℂ)+Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]; simp [Complex.normSq_apply]; norm_num
  rw [norm_mul,e]

theorem norm_neg_ray (Q : ℂ) : ‖(1-Complex.I)*Q‖ = Real.sqrt 2 * ‖Q‖ := by
  have e : ‖(1:ℂ)-Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]; simp [Complex.normSq_apply]; norm_num
  rw [norm_mul,e]

theorem anchor_radii {A B C Q : ℂ} {t : ℝ}
    (h : C-A = Complex.I*(B-A)) (e : Q = B+(C-A))
    (cut : B = t*(-1+Complex.I)*Q) (pt : 0 ≤ t) :
    ‖C‖ = Real.sqrt 2 * ‖Q‖ + ‖B‖ := by
  have b : B = -(t:ℂ)*((1-Complex.I)*Q) := by rw [cut]; ring
  have c := anchor_face h e cut
  rw [c,b,mul_assoc,norm_mul,norm_pos_ray,norm_mul,norm_neg_ray,norm_neg,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg pt, abs_of_pos (by linarith : 0 < 1+t)]
  ring

theorem other_radii {A B C Q : ℂ} {t : ℝ}
    (h : C-A = Complex.I*(B-A)) (e : Q = B+(C-A))
    (cut : C = -t*(1+Complex.I)*Q) (pt : 0 ≤ t) :
    ‖B‖ = Real.sqrt 2 * ‖Q‖ + ‖C‖ := by
  have c : C = -(t:ℂ)*((1+Complex.I)*Q) := by rw [cut]; ring
  have b := other_face h e cut
  rw [b,c,mul_assoc,norm_mul,norm_neg_ray,norm_mul,norm_pos_ray,norm_neg,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg pt, abs_of_pos (by linarith : 0 < 1+t)]
  ring

theorem lifted_indices {u v : ℝ} {j : ℤ} (hu : u = 135 ∨ u = 495)
    (hv : 225 ≤ v) (ray : v = 45+360*j) :
    1 ≤ j ∧ ∃ k : ℤ, 0 ≤ k ∧ v+90 = u+360*k := by
  have hj : 1 ≤ j := by
    by_contra! e
    have s : (j:ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    linarith
  refine ⟨hj,?_⟩
  rcases hu with a|a
  · exact ⟨j,by omega,by linarith⟩
  · exact ⟨j-1,by omega,by push_cast; linarith⟩

theorem opposite_index {u : ℝ} {j : ℤ} (h : u = -45+360*j)
    (lo : 135 ≤ u) (hi : u ≤ 495) : u = 315 := by
  have a : (0:ℝ) < j := by linarith
  have b : (j:ℝ) < 2 := by linarith
  have c : 0 < j := by exact_mod_cast a
  have d : j < 2 := by exact_mod_cast b
  rw [show j = 1 by omega] at h
  norm_num at h
  exact h

theorem radial_excess {y f x q z l : ℝ}
    (ray : f = Real.sqrt 2*q+l) (outer : f ≤ y)
    (shift : x < q) (last : z ≤ l) :
    Real.sqrt 2*x+z < y := by
  linarith [mul_lt_mul_of_pos_left shift (Real.sqrt_pos_of_pos (show (0:ℝ) < 2 by norm_num))]

theorem band_exclusion {x y z dx dz : ℝ}
    (big : Real.sqrt 2*x+z < y) (pos : 0 ≤ y)
    (bx : dx*y ≤ x) (bz : dz*y ≤ z) (threshold : 1 ≤ Real.sqrt 2*dx+dz) : False := by
  linarith [mul_le_mul_of_nonneg_left bx (Real.sqrt_nonneg 2),
    mul_le_mul_of_nonneg_right threshold pos]

theorem radius_pair {x y z : ℝ} (rise : Real.sqrt 2*x+z < y)
    (nonneg : 0 ≤ z) : Real.sqrt 2*x < y := by linarith

theorem pivot_norms {A B C Q : ℂ}
    (h : C-A = Complex.I*(B-A)) (e : Q = B+(C-A)) :
    ‖C-Complex.I*B‖ = Real.sqrt 2*‖A‖ ∧
    ‖Q-(1+Complex.I)*B‖ = ‖A‖ := by
  rw [show C-Complex.I*B = (1-Complex.I)*A by linear_combination h,
    show Q-(1+Complex.I)*B = -Complex.I*A by linear_combination e+h]
  rw [norm_neg_ray, norm_mul, norm_neg, Complex.norm_I,one_mul]
  exact ⟨rfl,rfl⟩

theorem pivot_stays_inside {A B C Q : ℂ} {r : ℝ} {U : Set ℂ}
    (h : C-A = Complex.I*(B-A)) (e : Q = B+(C-A))
    (safe : Metric.ball ((1+Complex.I)*B) r ⊆ U) (small : ‖A‖ < r) : Q ∈ U := by
  apply safe
  rw [Metric.mem_ball, dist_eq_norm, (pivot_norms h e).2]
  exact small

theorem side_floor {A B : ℂ} {d : ℝ} (b : d ≤ ‖B‖) (a : ‖A‖ ≤ d/2) :
    d/2 ≤ ‖B-A‖ := by linarith [norm_sub_norm_le B A]

theorem component_floor {X : Type*} [TopologicalSpace X] {S : Set X}
    (k : IsCompact S) (ne : S.Nonempty) {A B : X → ℂ}
    (ca : ContinuousOn A S) (cb : ContinuousOn B S)
    (sep : ∀ x ∈ S, A x ≠ B x) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, d ≤ ‖B x-A x‖ := by
  obtain ⟨x,hx,low⟩ := k.exists_isMinOn ne (cb.sub ca).norm
  exact ⟨_,norm_pos_iff.mpr (sub_ne_zero.mpr (sep x hx).symm),fun y hy => low hy⟩

theorem lifted_endpoint {b q m : ℝ} (hb : b = m+135)
    (cut : 135 ≤ b-q) (inside : m < q) : False := by linarith

theorem positive_hit {K : Type*} [MetricSpace K] [CompactSpace K]
    {I J : Set K} {A B C Q : K → ℂ} {G : Set ℂ}
    (ci : IsClosed I) (cj : IsClosed J)
    (ca : Continuous A) (cb : Continuous B)
    (contacts : ∀ x, A x ∈ G ∧ B x ∈ G ∧ C x ∈ G)
    (tri : ∀ x, C x-A x = Complex.I*(B x-A x))
    (corner : ∀ x, Q x = B x+(C x-A x))
    (sep : ∀ x, A x ≠ B x)
    (low high : ℝ → ℝ) (m : ℝ)
    (front : ∀ y, m+405 < y → high y ≤ Real.sqrt 2*low (y-45)+low (y+90))
    (back : ∀ y, m+315 < y → high y ≤ Real.sqrt 2*low (y+45)+low (y+270))
    (ends : ∀ x ∈ J, Q x ∈ G ∨
      (∃ t y : ℝ, 0 ≤ t ∧ B x = t*(-1+Complex.I)*Q x ∧ m+405 < y ∧
        ‖C x‖ ≤ high y ∧ low (y-45) < ‖Q x‖ ∧ low (y+90) ≤ ‖B x‖) ∨
      (∃ t y : ℝ, 0 ≤ t ∧ C x = -t*(1+Complex.I)*Q x ∧ m+315 < y ∧
        ‖B x‖ ≤ high y ∧ low (y+45) < ‖Q x‖ ∧ low (y+270) ≤ ‖C x‖))
    (deg : Set K → ℤ)
    (initial : ∀ U, IsClopen U → I ⊆ U → Disjoint U J → deg U = 1)
    (balance : ∀ U, IsClopen U → deg U = 0) :
    ∃ S : Set K, IsCompact S ∧ IsConnected S ∧ (I ∩ S).Nonempty ∧
      (∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, d ≤ ‖B x-A x‖) ∧
      (∃ x ∈ S, Q x ∈ G) ∧ Exchange.HasCenteredSquare G := by
  obtain ⟨S,sk,sc,si,y,yj,ys⟩ := SpiralCancellation.transport ci cj deg 1
    (by norm_num) initial balance
  have hit : Q y ∈ G := by
    rcases ends y yj with e|⟨t,u,p,cut,h,f,q,l⟩|⟨t,u,p,cut,h,f,q,l⟩
    · exact e
    · have big := radial_excess (anchor_radii (tri y) (corner y) cut p) f q l
      exact False.elim ((not_lt_of_ge (front u h)) big)
    · have big := radial_excess (other_radii (tri y) (corner y) cut p) f q l
      exact False.elim ((not_lt_of_ge (back u h)) big)
  have nonzero : C y-B y ≠ 0 := by
    intro h
    have k := tri y
    rw [sub_eq_zero.mp h] at k
    have n : (1:ℂ)-Complex.I ≠ 0 := by
      intro e
      have f := congrArg Complex.re e
      norm_num at f
    have l : ((1:ℂ)-Complex.I)*(B y-A y) = 0 := by linear_combination k
    exact sep y (sub_eq_zero.mp ((mul_eq_zero.mp l).resolve_left n)).symm
  obtain ⟨a,b,c⟩ := contacts y
  exact ⟨S,sk,sc,si,component_floor sk sc.nonempty ca.continuousOn cb.continuousOn
    (fun x _ => sep x),⟨y,ys,hit⟩,
    SpiralSupportWall.partner_square a b c hit nonzero (Or.inl (tri y)) (corner y)⟩

theorem second_pivot {A B C Q : ℂ} (h : C-A = Complex.I*(B-A))
    (e : Q = B+(C-A)) (p : C = 0) :
    B = (1+Complex.I)*A ∧ Q = Complex.I*A := by
  have a := (LiftedRise.predicted h e).1
  rw [p] at a e
  have b : B = (1+Complex.I)*A := by
    linear_combination -((1+Complex.I)/2)*a + (B/2)*Complex.I_sq
  exact ⟨b, by rw [e,b]; ring⟩

open scoped Classical

variable {K : Type*} [MetricSpace K] [CompactSpace K]

/-- Signed degree is computed separately on each component meeting the finite slice. -/
theorem component_balance (I : Finset K) (w : K → ℤ) {J : Set K} (cj : IsClosed J)
    (balance : ∀ U : Set K, IsClopen U → Disjoint U J → (∑ y ∈ I with y ∈ U, w y) = 0)
    {x : K} (miss : Disjoint (connectedComponent x) J) :
    (∑ y ∈ I with connectedComponent y = connectedComponent x, w y) = 0 := by
  let R := J ∪ ((I : Set K) \ connectedComponent x)
  have cr : IsClosed R := cj.union (I.finite_toSet.diff).isClosed
  obtain ⟨U,hu,sub,out⟩ := (OuterArc.clopen_separation_iff
    (isClosed_singleton (x := x)) cr).mpr (by
      rintro z (rfl : z = x)
      apply disjoint_left.mpr
      rintro y hy (hj|hi)
      · exact disjoint_left.mp miss hy hj
      · exact hi.2 hy)
  have he : I.filter (fun y => connectedComponent y = connectedComponent x) =
      I.filter (fun y => y ∈ U) := by
    ext y
    simp only [Finset.mem_filter, connectedComponent_eq_iff_mem]
    constructor
    · exact fun h => ⟨h.1,hu.connectedComponent_subset (sub (mem_singleton x)) h.2⟩
    · rintro ⟨hi,hy⟩
      refine ⟨hi,?_⟩
      by_contra h
      exact disjoint_left.mp out hy (Or.inr ⟨hi,h⟩)
  rw [he]
  exact balance U hu (out.mono_right subset_union_left)

/-- A positive total selects an actual component with positive degree reaching an exit. -/
theorem positive_component (I : Finset K) (w : K → ℤ) {J : Set K} (cj : IsClosed J)
    (pos : 0 < ∑ y ∈ I, w y)
    (balance : ∀ U : Set K, IsClopen U → Disjoint U J → (∑ y ∈ I with y ∈ U, w y) = 0) :
    ∃ x ∈ I, 0 < (∑ y ∈ I with connectedComponent y = connectedComponent x, w y) ∧
      (connectedComponent x ∩ J).Nonempty := by
  classical
  have hp : 0 < ∑ S ∈ I.image connectedComponent,
      ∑ y ∈ I with connectedComponent y = S, w y := by
    have e := Finset.sum_fiberwise_of_maps_to (s := I) (g := connectedComponent)
      (t := I.image connectedComponent) (fun y hy => Finset.mem_image_of_mem _ hy) w
    rw [e]
    exact pos
  apply Classical.byContradiction
  intro no
  apply (not_le_of_gt hp)
  apply Finset.sum_nonpos
  intro S hS
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hS
  by_contra! p
  have miss : Disjoint (connectedComponent x) J := by
    exact disjoint_left.mpr fun y hy hj => no ⟨x,hx,p,y,hy,hj⟩
  exact (ne_of_gt p) (component_balance I w cj balance miss)

/-- Two isolated, oppositely signed slice points must reconnect if no exit is available. -/
theorem pair_reconnect {x y : K} (balance : ∀ U : Set K, IsClopen U →
    (if x ∈ U then (1:ℤ) else 0) - (if y ∈ U then (1:ℤ) else 0) = 0) :
    y ∈ connectedComponent x := by
  by_contra h
  obtain ⟨U,hu,hx,hy⟩ := (OuterArc.clopen_separation_iff
    (isClosed_singleton (x := x)) (isClosed_singleton (x := y))).mpr (by
      simpa only [mem_singleton_iff, forall_eq, disjoint_singleton_right] using h)
  have m : x ∈ U := hx (mem_singleton x)
  have n : y ∉ U := fun p => disjoint_left.mp hy p (mem_singleton y)
  simpa [m,n] using balance U hu

end SquarePeg.PivotPassage
