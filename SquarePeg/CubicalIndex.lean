import SquarePeg.CubicalLocal

/-!
# A local mod-two index on a finite cube

The index is a sequence of bits. All comparisons of indices hold on
every sufficiently fine mesh. No limit of the sequence is presumed.
A spare axis allows a homotopy without changing the spatial mesh.
-/

noncomputable section
namespace SquarePeg.Cubical
open Set Filter
open scoped unitInterval Topology

abbrev Domain (ι : Type*) := ι → I

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axes (ι : Type*) [Fintype ι] : List (Option ι) :=
  (Finset.univ : Finset ι).toList.map some

omit [DecidableEq ι] in
@[simp] theorem mem_axes (i : ι) : some i ∈ axes ι := by simp [axes]

omit [DecidableEq ι] in
@[simp] theorem time_off : (none : Option ι) ∉ axes ι := by simp [axes]

omit [DecidableEq ι] in
theorem axes_nodup (ι : Type*) [Fintype ι] : (axes ι).Nodup :=
  Finset.univ.nodup_toList.map (fun _ _ h => Option.some.inj h)

def space (x : Domain (Option ι)) : Domain ι := fun i => x (some i)

omit [DecidableEq ι] [Fintype ι] in
theorem continuous_space : Continuous (space (ι := ι)) :=
  continuous_pi (fun _ => continuous_apply _)

/-- Extend a spatial vector by a dummy coordinate. -/
def lift (F : Domain ι → ι → ℝ) (x : Domain (Option ι)) (j : Option ι) : ℝ :=
  match j with
  | none => 0
  | some i => F (space x) i

def weight (F : Domain ι → ι → ℝ) (n : ℕ) (x : Node (Option ι)) : Bit :=
  charge (label (lift F) n) (axes ι) (axes ι).toFinset x

def index (F : Domain ι → ι → ℝ) (W : Domain ι → Bit) (n : ℕ) : Bit :=
  box n (axes ι) (fun x => W (space (sample n x)) * weight F n x) 0

def Interior (x : Domain ι) : Prop := ∀ i, x i ≠ 0 ∧ x i ≠ 1

def Strict (F : Domain ι → ι → ℝ) : Prop :=
  ∀ i x, (x i = 0 → F x i < 0) ∧ (x i = 1 → 0 < F x i)

variable {F : Domain ι → ι → ℝ} {W V : Domain ι → Bit} {n : ℕ}

omit [DecidableEq ι] [Fintype ι] in
theorem Strict.interior (hf : Strict F) {x : Domain ι} (hx : F x = 0) : Interior x := by
  intro i
  have he : F x i = 0 := congrFun hx i
  exact ⟨fun h => ((hf i x).1 h).ne he,fun h => ((hf i x).2 h).ne he.symm⟩

@[simp] theorem index_zero (F : Domain ι → ι → ℝ) (n : ℕ) :
    index F (fun _ => 0) n = 0 := by simp [index]

theorem index_one (hf : Strict F) (hn : 0 < n) : index F (fun _ => 1) n = 1 := by
  let f (j : Option ι) (x : Node (Option ι)) :=
    match j with
    | none => if x none = 0 then (0 : Bit) else 1
    | some i => label (lift F) n (some i) x
  have hs : Sides n f := by
    rintro (_|i) x
    · constructor
      · intro hx; simp [f,hx]
      · intro hx; simp [f,hx,hn.ne']
    · constructor
      · intro hx
        exact if_pos ((hf i _).1 (by simp [space,sample,hx]))
      · intro hx
        exact if_neg ((hf i _).2 (by simp [space,sample,hx,Grid.node_last hn])).asymm
  have h := total_charge (axes_nodup ι) hs (x := 0) (fun _ _ => rfl)
  have he : ∀ x, weight F n x = charge f (axes ι) (axes ι).toFinset x := by
    intro x
    have h' := charge_shift (f := label (lift F) n) (g := f)
      (l := axes ι) (s := (axes ι).toFinset) (x := x) 0 (by
        rintro (_|i) hi z _
        · exact (time_off hi).elim
        · rw [add_zero])
    simpa [weight] using h'
  simpa only [index,one_mul,he] using h

private def along (H : I × Domain ι → ι → ℝ) (x : Domain (Option ι)) (j : Option ι) : ℝ :=
  match j with
  | none => 0
  | some i => H (split x) i

private theorem slice_value (H : I × Domain ι → ι → ℝ) (M : I × Domain ι → Bit)
    (n k : ℕ) :
    box n (axes ι)
        (marked (label (along H) n) (axes ι) (M ∘ split ∘ sample n) (axes ι).toFinset)
        (axis none k) =
    index (fun x => H (Grid.node n k,x)) (fun x => M (Grid.node n k,x)) n := by
  have hp (z : Node (Option ι)) (hz : z none = 0) :
      split (sample n (z+axis none k)) = (Grid.node n k,space (sample n z)) := by
    apply Prod.ext
    · simp [split,sample,hz]
    · funext i
      simp [split,space,sample,axis]
  apply marked_slice (g := label (lift (fun x => H (Grid.node n k,x))) n)
    (v := fun z => M (Grid.node n k,space (sample n z))) time_off
  · rintro (_|i) hi z hz
    · exact (time_off hi).elim
    · simp only [label,along,hp z hz,lift]
  · intro z hz
    exact congrArg M (hp z hz)

/-- A mask selects any part of the zero set which is locally constant
there in the ambient space. Only the selected zeros must avoid the sides. -/
theorem index_homotopy {H : I × Domain ι → ι → ℝ} {M : I × Domain ι → Bit}
    (hc : Continuous H)
    (hw : ∀ z, H z = 0 → ∀ᶠ y in 𝓝 z, M y = M z)
    (hi : ∀ z, H z = 0 → M z ≠ 0 → Interior z.2) :
    ∀ᶠ n : ℕ in atTop,
      index (fun x => H (0,x)) (fun x => M (0,x)) n =
      index (fun x => H (1,x)) (fun x => M (1,x)) n := by
  have hl : (none :: axes ι).Nodup := List.nodup_cons.mpr ⟨time_off,axes_nodup ι⟩
  have cf : Continuous (along H) := by
    apply continuous_pi
    rintro (_|i)
    · exact continuous_const
    exact (continuous_apply i).comp (hc.comp continuous_split)
  have root (x) (h : Root (axes ι) (along H) x) : H (split x) = 0 :=
    funext (fun i => h _ (mem_axes i))
  have hw' (x) (h : Root (axes ι) (along H) x) :
      ∀ᶠ y in 𝓝 x, (M ∘ split) y = (M ∘ split) x :=
    (continuous_split.tendsto x).eventually (hw _ (root x h))
  have hi' (x) (h : Root (axes ι) (along H) x) (hn : (M ∘ split) x ≠ 0) :
      Inner (axes ι) x := by
    rintro (_|i) hm
    · exact (time_off hm).elim
    exact hi _ (root x h) hn i
  filter_upwards [eventually_gt_atTop (0:ℕ),marked_ends hl cf hw' hi'] with n hn he
  have h₀ := slice_value H M n 0
  have h₁ := slice_value H M n n
  rw [axis_zero,Grid.node_zero] at h₀
  rw [Grid.node_last hn] at h₁
  exact h₀.symm.trans (he.trans h₁)

end SquarePeg.Cubical
