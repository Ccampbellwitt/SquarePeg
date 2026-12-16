import SquarePeg.ExteriorFrame

/-! Reparametrize a support gap on the full unit interval and orient its
normal outwards at the fixed anchor. -/
noncomputable section
namespace SquarePeg.Support
open Set Exchange AlignedIncidence
open scoped unitInterval

private theorem rescale {x y : I} (lt : x < y) :
    ∃ r : I → I, Continuous r ∧ StrictMono r ∧ r 0 = x ∧ r 1 = y ∧
      ∀ t, r t ∈ Icc x y := by
  have h : 0 < y.val - x.val := sub_pos.mpr lt
  let a := fun t : I => x.val + t.val * (y.val - x.val)
  have ha (t) : a t ∈ Icc x.val y.val := by
    unfold a
    exact ⟨le_add_of_nonneg_right (mul_nonneg t.property.1 h.le),
      by linarith [mul_le_mul_of_nonneg_right t.property.2 h.le]⟩
  let r := fun t : I => (⟨a t,x.property.1.trans (ha t).1,(ha t).2.trans y.property.2⟩ : I)
  refine ⟨r,by unfold r a; fun_prop,fun u v huv => ?_,?_,?_,fun t => ⟨(ha t).1,(ha t).2⟩⟩
  · change a u < a v
    exact add_lt_add_left (mul_lt_mul_of_pos_right (show u.val < v.val from huv) h) _
  · apply Subtype.ext; simp [r,a]
  · apply Subtype.ext; simp [r,a]

theorem Gap.frame {γ : Circle → ℂ} {ρ : ℂ → ℝ} {f : I → Position} {x y : I}
    (g : Gap γ f x y) (hγ : Continuous γ) (inj : Function.Injective γ)
    (d : Defining γ ρ) (change : Changes (readPhase (phase γ ρ) ∘ f) x y) :
    ∃ rev n Q C W, Frame γ ρ rev n Q C W := by
  obtain ⟨r,cr,mr,rx,ry,hr⟩ := rescale g.lt
  obtain ⟨cf,fi,_,hn,fix⟩ := g.motion
  let n := (f 0).1
  let q := fun t => γ (f t).2.1
  let c := fun t => γ (f t).2.2
  let w := fun t => depth n (c t) - depth n (q t)
  have wx (z) := g.left z
  have wy (z) := g.right z
  simp only [hn] at wx wy
  have pos (s) : 0 < w (r s) := by
    simpa only [w,n,c,q,hn,depth_sub] using g.positive hγ inj (r s) (hr s)
  have endw : w (r 1) = w x := by
    rw [ry]
    unfold w n c q
    linarith [(wx (f y).2.1).1,(wx (f y).2.2).2,(wy (f x).2.1).1,(wy (f x).2.2).2]
  have inner (s) (hs : s ∈ Ioo (0:I) 1) : w (r s) < w x := by
    apply lt_of_not_ge
    intro bad
    apply g.between (r s) ⟨rx ▸ mr hs.1,ry ▸ mr hs.2⟩
    intro z
    rw [hn]
    unfold w n c q at bad
    constructor <;> linarith [(wx z).1,(wx z).2,(wx (f (r s)).2.1).1,(wx (f (r s)).2.2).2]
  have bounds (z) (hz : 0 ≤ ρ z) : depth n (q x) ≤ depth n z ∧ depth n z ≤ depth n (c x) := by
    simpa only [n,q,c,hn] using d.bounds g.left hz
  have transport {F : I → Circle} (eq : ∀ s, F s = readPhase (phase γ ρ) (f (r s))) :
      Changes F 0 1 := by
    obtain ⟨L,cl,el,diff⟩ := change
    refine ⟨L ∘ r,cl.comp cr.continuousOn (fun s _ => hr s),fun s _ => ?_,?_⟩
    · rw [eq]; exact el _ (hr s)
    · simpa only [eq,Function.comp_apply,rx,ry] using diff
  rcases fix with l|u
  · have q0 (s) : q s = q 0 := congrArg γ (l s)
    have neg (z) : depth (antipode n) z = -depth n z := by simp [depth,div_neg]
    have val (s) : depth (antipode n) (c (r s) - q 0) = -w (r s) := by
      unfold w
      rw [neg,depth_sub,q0 (r s)]
    refine ⟨false,antipode n,q 0,c ∘ r,w x,⟨_,rfl⟩,hγ.comp (cf.snd.snd.comp cr),?_,
      fun s => ⟨_,rfl⟩,?_,?_,?_,?_,?_,transport ?_⟩
    · intro a b e
      exact mr.injective (fi (Prod.ext ((hn _).trans (hn _).symm)
        (Prod.ext ((l _).trans (l _).symm) (inj e))))
    · intro z hz
      unfold w
      rw [neg,depth_sub,q0 x]
      have h := bounds z hz
      rw [q0 x] at h
      constructor <;> linarith [h.1,h.2]
    · intro s; rw [Function.comp_apply,val]; exact neg_neg_of_pos (pos s)
    · rw [Function.comp_apply,val,rx]
    · rw [Function.comp_apply,val,endw]
    · intro s hs; rw [Function.comp_apply,val]; exact neg_lt_neg (inner s hs)
    · intro s
      change bearing (SideIndex.probe ρ (q 0) (c (r s))) =
        bearing (SideIndex.probe ρ (q (r s)) (c (r s)))
      rw [q0 (r s)]
  · have c0 (s) : c s = c 0 := congrArg γ (u s)
    have val (s) : depth n (q (r s) - c 0) = -w (r s) := by
      unfold w
      rw [depth_sub,c0 (r s),neg_sub]
    refine ⟨true,n,c 0,q ∘ r,w x,⟨_,rfl⟩,hγ.comp (cf.snd.fst.comp cr),?_,
      fun s => ⟨_,rfl⟩,?_,?_,?_,?_,?_,transport ?_⟩
    · intro a b e
      exact mr.injective (fi (Prod.ext ((hn _).trans (hn _).symm)
        (Prod.ext (inj e) ((u _).trans (u _).symm))))
    · intro z hz
      unfold w
      rw [depth_sub,c0 x]
      have h := bounds z hz
      rw [c0 x] at h
      constructor <;> linarith [h.1,h.2]
    · intro s; rw [Function.comp_apply,val]; exact neg_neg_of_pos (pos s)
    · rw [Function.comp_apply,val,rx]
    · rw [Function.comp_apply,val,endw]
    · intro s hs; rw [Function.comp_apply,val]; exact neg_lt_neg (inner s hs)
    · intro s
      change bearing (SideIndex.probe ρ (q (r s)) (c 0)) =
        bearing (SideIndex.probe ρ (q (r s)) (c (r s)))
      rw [c0 (r s)]

end SquarePeg.Support
