import SquarePeg.JordanCarrier
import SquarePeg.GridCube

/-! A signed grid computation with a moving marker. The sample at a
vertex on a coordinate plane is assigned sign zero. The correction term
in the vertical sum allows folds and whole intervals of exact zeros. -/
noncomputable section
namespace SquarePeg.JointSlice
open Set Filter Topology LocalDegree Grid
open scoped unitInterval

def bit (r : ℝ) : ℤ := if r ≤ 0 then 0 else 1

variable {X : Type*} [MetricSpace X]

theorem fine [CompactSpace X] (e : X → ℝ) (ce : Continuous e) (R : X → Prop)
    (ok : ∀ x, e x ≤ 0 → ∀ᶠ y in 𝓝 x, R y) :
    ∃ δ > (0:ℝ), ∀ x, e x < δ → R x := by
  let K := (interior {x | R x})ᶜ
  have pos (x) (h : x ∈ K) : 0 < e x :=
    lt_of_not_ge fun t => h (mem_interior_iff_mem_nhds.mpr (ok x t))
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,lo⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMinOn h ce.continuousOn
    refine ⟨e x,pos x hx,fun y hy => ?_⟩
    by_contra m
    exact (not_le_of_gt hy) (lo (show y ∈ K from fun p => m (interior_subset p)))
  exact ⟨1,one_pos,fun x _ => by
    by_contra no
    exact h ⟨x,fun p => no (interior_subset p)⟩⟩

theorem sign_near {r : X → ℝ} (cr : Continuous r) {x : X} (hx : r x ≠ 0) :
    ∀ᶠ y in 𝓝 x, bit (r y) = bit (r x) := by
  rcases lt_or_gt_of_ne hx with n | p
  · filter_upwards [(isOpen_lt cr continuous_const).mem_nhds n] with y hy
    exact (if_pos (show r y ≤ 0 from (show r y < 0 from hy).le)).trans (if_pos n.le).symm
  filter_upwards [(isOpen_lt continuous_const cr).mem_nhds p] with y hy
  simp [bit,not_le.mpr (show 0 < r y from hy),not_le.mpr p]

private theorem constant_on {A : Set X} (ca : IsClosed A) {g : X → ℤ}
    (cg : ContinuousOn g A) (x : X) :
    ∀ᶠ y in 𝓝 x, y ∈ A → g y = g x := by
  by_cases h : x ∈ A
  · have v := (cg x h).eventually ((isOpen_discrete ({g x} : Set ℤ)).mem_nhds
      (show g x ∈ ({g x} : Set ℤ) from rfl))
    rw [eventually_nhdsWithin_iff] at v
    exact v
  filter_upwards [ca.isOpen_compl.mem_nhds h] with y hy using fun u => (hy u).elim

theorem germ {r : X → ℝ} (cr : Continuous r) (P : Potential r) (x : X) :
    ∀ᶠ y in 𝓝 x, P.value y = P.neg x - bit (r y) * (P.neg x - P.pos x) := by
  filter_upwards [constant_on (isClosed_le cr continuous_const) P.cn x,
    constant_on (isClosed_le continuous_const cr) P.cp x] with y hn hp
  by_cases h : r y ≤ 0
  · simp [Potential.value,bit,h,hn h]
  simp [Potential.value,bit,h,hp (lt_of_not_ge h).le]

def adjusted (f b : X × I → ℝ) (a : X) (P : Potential (fun t => f (a,t))) (r : X) (t : I) :=
  P.value t + (bit (f (a,t)) - bit (f (r,t))) * bit (b (r,t))

def column (f b : X × I → ℝ) (r : X) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (bit (f (r,node n (j+1))) - bit (f (r,node n j))) *
    bit (b (r,node n j))

variable {f b : X × I → ℝ} (cf : Continuous f) (cb : Continuous b) (a : X)
  (P : Potential (fun t => f (a,t)))
  (separate : ∀ t, f (a,t) = 0 → b (a,t) ≠ 0)
  (jump : ∀ t (e : f (a,t) = 0), P.jump ⟨t,e⟩ = bit (b (a,t)))

include cf cb separate jump in
theorem adjusted_near (t : I) :
    ∀ᶠ y in 𝓝 (a,t), adjusted f b a P y.1 y.2 =
      P.neg t - bit (f y) * (P.neg t - P.pos t) := by
  have g := germ (r := fun s => f (a,s)) (cf.comp (continuous_const.prodMk continuous_id)) P t
  have sub := (continuous_snd.tendsto (a,t)).eventually g
  by_cases e : f (a,t) = 0
  · have j : P.neg t - P.pos t = bit (b (a,t)) := jump t e
    filter_upwards [sub, sign_near cb (separate t e)] with y gy by'
    simp only [adjusted,gy,j,by']
    ring
  have stable := sign_near cf e
  have back : Continuous (fun y : X × I => (a,y.2)) := continuous_const.prodMk continuous_snd
  filter_upwards [sub,stable,(back.tendsto (a,t)).eventually stable] with y gy fy hy
  simp only [adjusted,gy,fy,hy,sub_self,zero_mul,add_zero]


variable [CompactSpace X]

include cf cb separate jump in
theorem edge_radius :
    ∃ δ > (0:ℝ), ∀ (r : X) (s t : I), dist r a < δ → dist t s < δ →
      adjusted f b a P r s - adjusted f b a P r t =
      (bit (f (r,t)) - bit (f (r,s))) * bit (b (r,s)) := by
  let R := fun x : X × I × I =>
    adjusted f b a P x.1 x.2.1 - adjusted f b a P x.1 x.2.2 =
    (bit (f (x.1,x.2.2)) - bit (f (x.1,x.2.1))) * bit (b (x.1,x.2.1))
  let e := fun x : X × I × I => max (dist x.1 a) (dist x.2.2 x.2.1)
  have ce : Continuous e := by unfold e; fun_prop
  suffices ∃ δ > (0:ℝ), ∀ x, e x < δ → R x by
    obtain ⟨δ,p,h⟩ := this
    exact ⟨δ,p,fun r s t l u => h (r,s,t) (max_lt l u)⟩
  apply fine e ce
  rintro ⟨r,s,t⟩ h
  have er : r = a := dist_le_zero.mp (le_trans (le_max_left _ _) h)
  have et : t = s := dist_le_zero.mp (le_trans (le_max_right _ _) h)
  subst a t
  have ca : Continuous (fun x : X × I × I => (x.1,x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have cd : Continuous (fun x : X × I × I => (x.1,x.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have near := adjusted_near cf cb r P separate jump s
  have l := ca.tendsto (r,s,s)
  have u := cd.tendsto (r,s,s)
  by_cases z : f (r,s) = 0
  · have j : P.neg s - P.pos s = bit (b (r,s)) := jump s z
    filter_upwards [l.eventually near,u.eventually near,
      l.eventually (sign_near cb (separate s z))] with x left right eq
    dsimp only at left right eq
    unfold R
    rw [left,right,j,eq]
    ring
  filter_upwards [l.eventually near,u.eventually near,l.eventually (sign_near cf z),
    u.eventually (sign_near cf z)] with x left right p q
  dsimp only at left right p q
  simp [R,left,right,p,q]


include cf cb separate jump in
theorem column_near (ends : ∀ t : I, t = 0 ∨ t = 1 → f (a,t) = 0 → b (a,t) < 0) :
    ∃ δ > (0:ℝ), ∀ r : X, dist r a < δ → ∀ n : ℕ, 0 < n → 1 / (n:ℝ) < δ →
      column f b r n = P.index 0 1 := by
  have same (t : I) (end' : t = 0 ∨ t = 1) :
      ∀ᶠ r in 𝓝 a, adjusted f b a P r t = P.value t := by
    have c : Continuous (fun r : X => (r,t)) := continuous_id.prodMk continuous_const
    by_cases z : f (a,t) = 0
    · have eq : bit (b (a,t)) = 0 := if_pos (ends t end' z).le
      filter_upwards [(c.tendsto a).eventually (sign_near cb (separate t z))] with r h
      simp [adjusted,h,eq]
    filter_upwards [(c.tendsto a).eventually (sign_near cf z)] with r h
    simp [adjusted,h]
  obtain ⟨d,p,h⟩ := edge_radius cf cb a P separate jump
  obtain ⟨e,q,sub⟩ := Metric.mem_nhds_iff.mp ((same 0 (.inl rfl)).and (same 1 (.inr rfl)))
  refine ⟨min d e,lt_min p q,fun r hr n hn hs => ?_⟩
  have pair : adjusted f b a P r 0 = P.value 0 ∧ adjusted f b a P r 1 = P.value 1 :=
    sub (Metric.mem_ball.mpr (lt_min_iff.mp hr).2)
  trans ∑ j ∈ Finset.range n,
    (adjusted f b a P r (node n j) - adjusted f b a P r (node n (j+1)))
  · refine Finset.sum_congr rfl fun j hj => (h r _ _ (lt_min_iff.mp hr).1 ?_).symm
    rw [node_step hn (Finset.mem_range.mp hj)]
    exact (lt_min_iff.mp hs).1
  rw [Finset.sum_range_sub' (fun j => adjusted f b a P r (node n j)),node_zero,
    node_last hn,pair.1,pair.2]
  rfl

end SquarePeg.JointSlice
