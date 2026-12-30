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

end SquarePeg.JointSlice
