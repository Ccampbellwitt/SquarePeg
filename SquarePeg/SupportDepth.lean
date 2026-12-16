import SquarePeg.SupportSweep

/-! Strict width along a support gap by comparing real lifts on the four
edges obtained from two opposite pairs of extremizers. -/

noncomputable section
namespace SquarePeg.Support
open Set Real Exchange ChordAngle
open scoped unitInterval

variable {γ : Circle → ℂ}

private theorem fixedValue {H : Circle → ℝ} {L : Circle × Circle → ℝ}
    {u v w : Circle} {z : Circle}
    (hu : u ≠ w) (hv : v ≠ w)
    (cont : ContinuousOn L {p | p.1 ≠ p.2 ∧ H p.1 ≤ H p.2})
    (eq : ∀ p : Circle × Circle, p.1 ≠ p.2 → H p.1 ≤ H p.2 →
      p.1 * Circle.exp (L p) = z)
    (hw : ∀ t, H w ≤ H t) : L (w,u) = L (w,v) := by
  by_cases e : u = v
  · rw [e]
  obtain ⟨f,cf,_,a,b,avoid⟩ := avoiding_arc hu hv e
  have cl : Continuous (fun t => L (w,f t)) :=
    cont.comp_continuous (continuous_const.prodMk cf)
      (fun t => ⟨(avoid t).symm, hw _⟩)
  have same (t : I) (_ : t ∈ (univ : Set I)) : Circle.exp (L (w,f t)) = z / w :=
    by apply mul_left_cancel (a := w); rw [mul_div_cancel]; exact eq (w,f t) (avoid t).symm (hw _)
  simpa [a,b] using constant_exp isPreconnected_univ cl.continuousOn same
    (mem_univ (0:I)) (mem_univ (1:I))

private theorem depthArc (hγ : Continuous γ) (inj : Function.Injective γ)
    (n q : Circle) (c : I → Circle) (cc : Continuous c) (ic : Function.Injective c)
    (avoid : ∀ t, q ≠ c t)
    (lo : ∀ v, depth n (γ q) ≤ depth n (γ v))
    {x y : I}
    (hx : ∀ v, depth n (γ v) ≤ depth n (γ (c x)))
    (hy : ∀ v, depth n (γ v) ≤ depth n (γ (c y)))
    (s : I) (hs : s ∈ Icc x y) : depth n (γ q) < depth n (γ (c s)) := by
  classical
  let H := fun v => depth n (γ v)
  let S : Set (Circle × Circle) := {p | p.1 ≠ p.2 ∧ H p.1 ≤ H p.2}
  let a := fun p : S => p.val.1
  let b := fun p : S => p.val.2
  have ca : Continuous a := continuous_fst.comp continuous_subtype_val
  have cb : Continuous b := continuous_snd.comp continuous_subtype_val
  obtain ⟨r,l,_,_,cl,el⟩ := direction_adjustment hγ inj ca cb (continuous_const (y := n))
    (fun p => p.property.1) (fun p => by rw [depth_sub]; exact sub_nonneg.mpr p.property.2)
  obtain ⟨d,cd,ed⟩ := chord_gap ca cb (fun p => p.property.1)
  let L := fun p : Circle × Circle => if h : p ∈ S then l ⟨p,h⟩ else 0
  let D := fun p : Circle × Circle => if h : p ∈ S then d ⟨p,h⟩ else 0
  have cL : ContinuousOn L S := by
    rw [continuousOn_iff_continuous_restrict,show S.restrict L = l by funext p; simp [L,p.property]]
    exact cl
  have cD : ContinuousOn D S := by
    rw [continuousOn_iff_continuous_restrict,show S.restrict D = d by funext p; simp [D,p.property]]
    exact cd
  have eL (p) (hp : p ∈ S) : p.1 * Circle.exp (L p) = r n := by
    rw [show L p = l ⟨p,hp⟩ by simp [L,hp]]
    exact el ⟨p,hp⟩
  have eD (p) (hp : p ∈ S) : D p ∈ Ioo 0 (2*π) ∧ p.1 * Circle.exp (D p) = p.2 := by
    rw [show D p = d ⟨p,hp⟩ by simp [D,hp]]
    exact ed ⟨p,hp⟩
  -- L is constant along each minimum row. Subtracting the open parameter
  -- gap D gives the same property on maximum columns after transposition.
  have row (w : Circle) (h : ∀ v, H w ≤ H v) (u : w ≠ c x) (v : w ≠ c y) :
      L (w,c x) = L (w,c y) :=
    fixedValue u.symm v.symm cL (fun p h₁ h₂ => eL p ⟨h₁,h₂⟩) h
  let K := fun p : Circle × Circle => L p.swap - D p.swap
  have cK : ContinuousOn K {p | p.1 ≠ p.2 ∧ -H p.1 ≤ -H p.2} :=
    (cL.sub cD).comp continuous_swap.continuousOn (fun _ h => ⟨h.1.symm,neg_le_neg_iff.mp h.2⟩)
  have eK (p : Circle × Circle) (h : p.1 ≠ p.2) (le : -H p.1 ≤ -H p.2) :
      p.1 * Circle.exp (K p) = r n := by
    have hp : p.swap ∈ S := ⟨h.symm,neg_le_neg_iff.mp le⟩
    have e : p.2 * Circle.exp (D p.swap) = p.1 := (eD _ hp).2
    unfold K
    rw [Circle.exp_sub,← eL _ hp]
    calc
      _ = (p.2 * Circle.exp (D p.swap)) * (Circle.exp (L p.swap) / Circle.exp (D p.swap)) :=
        congrArg (· * _) e.symm
      _ = _ := by rw [mul_assoc,mul_div_cancel]; rfl
  have width : H q < H (c x) := width_pos hγ inj (p := (n,q,c x)) (fun v => ⟨lo v,hx v⟩)
  apply lt_of_not_ge
  intro bad
  have low : ∀ v, H (c s) ≤ H v := fun v => bad.trans (lo v)
  have col (w : Circle) (h : ∀ v, H v ≤ H w) :
      L (q,w) - D (q,w) = L (c s,w) - D (c s,w) := by
    have i : H q < H w := width.trans_le (h _)
    have j : H (c s) < H w := lt_of_le_of_lt bad i
    exact fixedValue (H := fun z => -H z) (L := K)
      (fun e => i.ne (congrArg H e)) (fun e => j.ne (congrArg H e)) cK eK
      (fun z => neg_le_neg (h z))
  have ix : c s ≠ c x := fun e => (not_le_of_gt width) (e ▸ bad : H (c x) ≤ H q)
  have iy : c s ≠ c y := fun e => (not_le_of_gt width) ((hy (c x)).trans (e ▸ bad))
  let F := fun t => D (q,c t)
  have ok (t) : (q,c t) ∈ S := ⟨avoid t,lo _⟩
  have cf : Continuous F := cD.comp_continuous (continuous_const.prodMk cc) ok
  have ef (t) : q * Circle.exp (F t) = c t := (eD _ (ok t)).2
  have fi : Function.Injective F := fun u v e => ic (by rw [← ef u,← ef v,e])
  -- Replacing q by c s shifts both endpoint gaps by a common real k.
  -- Monotonicity then keeps the shifted gap at s strictly inside a turn,
  -- though its exponential is one.
  let k := L (c s,c x) - L (q,c x)
  have delta : L (c s,c y) - L (q,c y) = k := by
    unfold k
    rw [row q lo (avoid x) (avoid y),row _ low ix iy]
  have dx := (eD (c s,c x) ⟨ix,low _⟩).1
  have dy := (eD (c s,c y) ⟨iy,low _⟩).1
  have bx : F x + k ∈ Ioo 0 (2*π) := by
    rw [show F x + k = D (c s,c x) by unfold F k; linarith [col _ hx]]
    exact dx
  have by' : F y + k ∈ Ioo 0 (2*π) := by
    rw [show F y + k = D (c s,c y) by unfold F; linarith [col _ hy]]
    exact dy
  have bs : F s + k ∈ Ioo 0 (2*π) := by
    rcases cf.strictMono_of_inj fi with m|m
    · exact ⟨bx.1.trans_le (add_le_add_right (m.monotone hs.1) _), lt_of_le_of_lt (add_le_add_right (m.monotone hs.2) _) by'.2⟩
    · exact ⟨by'.1.trans_le (add_le_add_right (m.antitone hs.2) _),
        lt_of_le_of_lt (add_le_add_right (m.antitone hs.1) _) bx.2⟩
  have ek : c s * Circle.exp k = q := by
    unfold k
    rw [Circle.exp_sub,← mul_div_assoc,eL (c s,c x) ⟨ix,low _⟩,← eL _ (ok x),mul_div_cancel_right]
  have one : Circle.exp (F s + k) = 1 := by
    apply mul_left_cancel (a := q)
    rw [Circle.exp_add,← mul_assoc,ef,ek,mul_one]
  exact apart bs.1 (by linarith [bs.2]) (by rw [one,Circle.exp_zero])

/-- Strict positivity includes both ends of the gap. -/
theorem Gap.positive {f : I → Position} {x y : I} (g : Gap γ f x y)
    (hγ : Continuous γ) (inj : Function.Injective γ) (s : I) (hs : s ∈ Icc x y) :
    0 < depth (f s).1 (γ (f s).2.2 - γ (f s).2.1) := by
  obtain ⟨cf,fi,ok,hn,fix⟩ := g.motion
  let n := (f 0).1
  let q := fun t => (f t).2.1
  let c := fun t => (f t).2.2
  have ex (v) := g.left v
  have ey (v) := g.right v
  simp only [hn] at ex ey
  rw [depth_sub,sub_pos,hn]
  rcases fix with l|r
  · have ic : Function.Injective c := by
      intro a b e
      exact fi (Prod.ext ((hn a).trans (hn b).symm) (Prod.ext ((l a).trans (l b).symm) e))
    rw [l]
    exact depthArc hγ inj n (q 0) c (cf.snd.snd) ic
      (fun t => by unfold q c; rw [← l t]; exact (ok t).1)
      (fun v => by unfold n q; rw [← l x]; exact (ex v).1)
      (x := x) (y := y) (fun v => (ex v).2) (fun v => (ey v).2) s hs
  · have iq : Function.Injective q := by
      intro a b e
      exact fi (Prod.ext ((hn a).trans (hn b).symm) (Prod.ext e ((r a).trans (r b).symm)))
    have neg (z) : depth (antipode n) z = -depth n z := by
      simp [depth,div_neg]
    have result := depthArc hγ inj (antipode n) (c 0) q (cf.snd.fst) iq
      (fun t => by unfold q c; rw [← r t]; exact (ok t).1.symm)
      (fun v => by rw [neg,neg,neg_le_neg_iff]; unfold c; rw [← r x]; exact (ex v).2)
      (x := x) (y := y) (fun v => by rw [neg,neg,neg_le_neg_iff]; exact (ex v).1)
      (fun v => by rw [neg,neg,neg_le_neg_iff]; exact (ey v).1) s hs
    rw [neg,neg,neg_lt_neg_iff] at result
    rw [r]
    exact result

end SquarePeg.Support
