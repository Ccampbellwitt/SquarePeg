import SquarePeg.QuarterSector

/-!
# Restoring all four strict parameter inequalities

Write d for a real increment to the next mark. Two adjacent
increments sum to a genuine diagonal gap. A vanishing increment
has a prescribed squared midpoint displacement. These properties
allow the displacement to be changed outside the desired order,
leaving a connected open sector sweep strictly inside it.
-/

noncomputable section
namespace SquarePeg.Quarter
open Set

variable {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
  {r : X → X} {z : X → ℂ}

private theorem slopes {u v k : ℝ} (ku : -1 < k) (kv : k < 1) (h : v^2 < u^2)
    (e : u*v+v*u = (2*k/(1-k^2))*(u*u-v*v)) : v = k*u := by
  have a : k^2 < 1 := by nlinarith
  have h₀ : (u + k*v)^2 ≠ 0 := by
    apply pow_ne_zero
    intro b
    have same : u = -(k*v) := by linarith
    rw [same,neg_sq,mul_pow] at h
    nlinarith [mul_le_mul_of_nonneg_right a.le (sq_nonneg v)]
  have m : (u*v+v*u)*(1-k^2) = 2*k*(u*u-v*v) := by
    rw [div_mul_eq_mul_div] at e
    exact (eq_div_iff (sub_pos.mpr a).ne').mp e
  have fac : (v - k*u)*(u+k*v) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp fac).resolve_right (fun eq => h₀ (by simp [eq])))

private def changeOrder (a b : ℝ) (w : ℂ) : ℂ :=
  if min a b ≤ 0 then 2 * (a - b : ℝ) * Complex.I else (a + b : ℝ) * w^2

private theorem changeOrder_step (a b : ℝ) (w : ℂ) :
    changeOrder b a (Complex.I * w) = -changeOrder a b w := by
  unfold changeOrder
  rw [min_comm b a]
  split_ifs
  · push_cast; ring
  · rw [mul_pow,Complex.I_sq,add_comm b a]
    ring

private theorem changeOrder_ne {a b : ℝ} {w : ℂ} (ab : 0 < a+b)
    (ne : 0 < min a b → w ≠ 0) :
    changeOrder a b w ≠ 0 := by
  unfold changeOrder
  split_ifs with e
  · have h : a - b ≠ 0 := by
      intro hh
      rcases min_le_iff.mp e with h|h <;> linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr h)) Complex.I_ne_zero
  · exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ab.ne') (pow_ne_zero 2 (ne (not_le.mp e)))

/-- Positive adjacent sums and the specified collision rule place the
entire connected sweep in the strict four-mark chamber. The first
coordinate can be chosen positive on it, and every slope in (-1,1)
is realized. Only the strictly ordered chamber needs to miss zero. -/
theorem ordered_sweep (hr : Continuous r) (four : ∀ p, r (r (r (r p))) = p)
    (hz : Continuous z) (rot : ∀ p, z (r p) = Complex.I * z p)
    (d : X → ℝ) (hd : Continuous d)
    (nz : ∀ p, 0 < d p → 0 < d (r p) → 0 < d (r (r p)) →
      0 < d (r (r (r p))) → z p ≠ 0)
    (adj : ∀ p, 0 < d p + d (r p))
    (corner : ∀ p, d p = 0 → z p ^ 2 = -2 * Complex.I) :
    ∃ S : Set X, IsConnected S ∧
      (∀ p ∈ S, 0 < d p ∧ 0 < d (r p) ∧ 0 < d (r (r p)) ∧ 0 < d (r (r (r p))) ∧
        |(z p).im| < (z p).re) ∧
      ∀ k : ℝ, -1 < k → k < 1 → ∃ p ∈ S, (z p).im = k * (z p).re := by
  let a := fun p => min (d p) (d (r (r p)))
  have ha : Continuous a := hd.min (hd.comp (hr.comp hr))
  have aa (p) : a (r (r p)) = a p := by unfold a; rw [four,min_comm]
  have ab (p) : 0 < a p + a (r p) := by
    have t := adj (r (r (r p)))
    rw [four] at t
    unfold a
    rcases le_total (d p) (d (r (r p))) with e|e <;>
      rcases le_total (d (r p)) (d (r (r (r p)))) with f|f <;>
      simp only [min_eq_left e,min_eq_right e,min_eq_left f,min_eq_right f] <;>
      linarith [adj p,adj (r p),adj (r (r p))]
  have flip (p) : z (r (r p)) = -z p := by
    rw [rot,rot,← mul_assoc,Complex.I_mul_I,neg_one_mul]
  have ac (p) (h : a p = 0) : z p ^ 2 = -2 * Complex.I := by
    simp only [Function.comp_apply] at h ⊢
    rcases min_eq_iff.mp h with e|e
    · exact corner p e.1
    · simpa only [flip,neg_sq] using corner _ e.1
  let F := fun p => changeOrder (a p) (a (r p)) (z p)
  have hf : Continuous F := by
    apply Continuous.if_le ((continuous_const.mul
      (Complex.continuous_ofReal.comp (ha.sub (ha.comp hr)))).mul continuous_const)
      ((Complex.continuous_ofReal.comp (ha.add (ha.comp hr))).mul (hz.pow 2))
      (ha.min (ha.comp hr)) continuous_const
    intro p h
    simp only [Function.comp_apply] at h ⊢
    rcases min_eq_iff.mp h with e|e
    · rw [e.1,ac p e.1]
      push_cast
      ring
    · have b := ac _ e.1
      rw [rot,mul_pow,Complex.I_sq] at b
      have z2 : z p ^ 2 = 2 * Complex.I := by
        rw [neg_one_mul,neg_mul,neg_inj] at b
        exact b
      rw [e.1,z2]
      push_cast
      ring
  have fstep (p) : F (r p) = -F p := by
    unfold F
    rw [aa,rot,changeOrder_step]
  have safe (p) (h : 0 < min (a p) (a (r p))) : z p ≠ 0 := by
    obtain ⟨u,v⟩ := lt_min_iff.mp h
    obtain ⟨s,t⟩ := lt_min_iff.mp u
    obtain ⟨k,l⟩ := lt_min_iff.mp v
    exact nz _ s k t l
  obtain ⟨T,ct,pos,all⟩ := open_half hr (Complex.continuous_re.comp hf)
    (Complex.continuous_im.comp hf) (fun p => by simp [fstep])
    (fun p => by simp [fstep]) (fun p e b =>
      changeOrder_ne (ab p) (safe p) (Complex.ext e b))
  have data (p) (hp : p ∈ T) :
      0 < a p ∧ 0 < a (r p) ∧ (z p).im^2 < (z p).re^2 ∧
      F p = (↑(a p + a (r p)) : ℂ) * (z p)^2 := by
    have h : 0 < (F p).re := pos p hp
    unfold F changeOrder at h
    split_ifs at h with e
    · simp at h
    · obtain ⟨l,m⟩ := lt_min_iff.mp (not_le.mp e)
      rw [Complex.re_ofReal_mul,sq,Complex.mul_re] at h
      have h' := pos_of_mul_pos_right h (ab p).le
      exact ⟨l,m,by nlinarith,if_neg e⟩
  have sweep (k : ℝ) (lo : -1 < k) (hi : k < 1) :
      ∃ p ∈ T, (z p).im = k * (z p).re := by
    obtain ⟨p,hp,eq⟩ := all (2*k/(1-k^2))
    obtain ⟨_,_,lt,ep⟩ := data p hp
    change (F p).im = _ * (F p).re at eq
    rw [ep,Complex.im_ofReal_mul,Complex.re_ofReal_mul,sq,Complex.mul_im,Complex.mul_re,
      mul_left_comm (2*k/(1-k^2))] at eq
    exact ⟨p,hp,slopes lo hi lt (mul_left_cancel₀ (ab p).ne' eq)⟩
  have nzr (p) (hp : p ∈ T) : (z p).re ≠ 0 := by
    have b := (data p hp).2.2.1
    intro e
    rw [e] at b
    nlinarith
  by_cases neg : ∃ p ∈ T, (z p).re < 0
  · obtain ⟨p,hp,lt⟩ := neg
    refine ⟨(r ∘ r) '' T,ct.image _ (hr.comp hr).continuousOn,?_,?_⟩
    · rintro _ ⟨q,hq,rfl⟩
      have rq : (z q).re < 0 := by
        apply lt_of_not_ge
        intro h
        obtain ⟨u,hu,e⟩ := ct.isPreconnected.intermediate_value hp hq
          (Complex.continuous_re.comp hz).continuousOn (show (0:ℝ) ∈ Icc (z p).re (z q).re
            from ⟨lt.le,h⟩)
        exact nzr u hu e
      obtain ⟨l,m,b,_⟩ := data q hq
      obtain ⟨l₀,l₂⟩ := lt_min_iff.mp l
      obtain ⟨l₁,l₃⟩ := lt_min_iff.mp m
      simp only [Function.comp_apply,four,flip,Complex.neg_im,Complex.neg_re,abs_neg]
      exact ⟨l₂,l₃,l₀,l₁,abs_lt.mpr ⟨by nlinarith,by nlinarith⟩⟩
    · intro k lo hi
      obtain ⟨p,hp,ep⟩ := sweep k lo hi
      exact ⟨_,⟨p,hp,rfl⟩,by simp [flip,ep]⟩
  · push_neg at neg
    refine ⟨T,ct,?_,sweep⟩
    intro p hp
    obtain ⟨l,m,b,_⟩ := data p hp
    obtain ⟨l₀,l₂⟩ := lt_min_iff.mp l
    obtain ⟨l₁,l₃⟩ := lt_min_iff.mp m
    have h := neg p hp
    exact ⟨l₀,l₁,l₂,l₃,abs_lt.mpr ⟨by nlinarith,by nlinarith⟩⟩

end SquarePeg.Quarter
