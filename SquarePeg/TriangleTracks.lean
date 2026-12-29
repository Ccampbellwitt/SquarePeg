import SquarePeg.HorizontalBases

/-! Any closed condition forced by crossing the quadrant persists on
a connected set all the way from the initial edge to the level. -/

noncomputable section
namespace SquarePeg.GapDeformation
open Set Support Exchange AlignedIncidence SideIndex
open scoped unitInterval

def Region (F : Box → ℂ) (d : Box → ℝ) : Set Box :=
  {p | 0 ≤ d p ∧ 0 ≤ (F p).re ∧ 0 ≤ (F p).im}

def Crosses (A : Set Box) (d : Box → ℝ) : Prop :=
  ∃ S ⊆ A, IsCompact S ∧ IsConnected S ∧
    (∃ p ∈ S, d p = 0) ∧ (∃ p ∈ S, p.2 = 0)

theorem barrier (F : Box → ℂ) (d : Box → ℝ)
    (cf : Continuous F) (cd : Continuous d)
    (start : Changes (fun u => bearing (F (u,0))) 0 1)
    (ini : ∀ u : I, (F (u,0)).re ≤ d (u,0))
    (ends : ∀ u : I, u = 0 ∨ u = 1 → ∀ v : I, Clear (F (u,v)) (d (u,v)))
    (finish : ∀ u : I, Clear (F (u,1)) (d (u,1)))
    (A : Set Box) (closed : IsClosed A)
    (meets : ∀ S ⊆ Region F d, IsCompact S → IsConnected S →
      (∃ p ∈ S, (F p).im = 0) → (∃ p ∈ S, (F p).re = 0) → ∃ p ∈ S, p ∈ A) :
    (∃ p, 0 ≤ d p ∧ F p = 0) ∨ Crosses (Region F d ∩ A) d := by
  apply or_iff_not_imp_left.mpr
  intro nz
  by_contra bad
  have ca := Complex.continuous_re.comp cf
  have cb := Complex.continuous_im.comp cf
  have compact : IsCompact (Region F d ∩ A) :=
    (((isClosed_le continuous_const cd).inter ((isClosed_le continuous_const ca).inter
      (isClosed_le continuous_const cb))).inter closed).isCompact
  obtain ⟨f,cf',one,zero,bin,bnd⟩ := RayEscape.mask compact
    (isClosed_eq cd (continuous_const (y := (0:ℝ))))
    (isClosed_eq (continuous_snd (X := I)) (continuous_const (y := (0:I)))) bad
  let l := fun p => d p - f p * (|d p| + 1)
  have cl : Continuous l := cd.sub (cf'.mul (cd.abs.add continuous_const))
  have le (p) : l p ≤ d p := sub_le_self _ (mul_nonneg (bnd p).1 (by positivity))
  have init (u : I) : (F (u,0)).re ≤ l (u,0) := by
    simpa [l,zero (u,0) rfl] using ini u
  rcases spanning F l cf cl start init
    (fun u hu v => (ends u hu v).down (le _)) (fun u => (finish u).down (le _))
    with ⟨p,h⟩ | ⟨S,hs,cs,ts,ax,ay⟩
  · exact nz ⟨p,h.1.trans (le p),h.2⟩
  have sub : S ⊆ Region F d := fun w hw =>
    ⟨le_trans (hs hw).1.ge (le w),(hs hw).2⟩
  obtain ⟨p,hp,a⟩ := meets S sub cs ts ax ay
  have mem : p ∈ Region F d ∩ A := ⟨sub hp,a⟩
  have e := (hs hp).1
  unfold l at e
  rcases bin p mem with t|t
  · rw [t,zero_mul,sub_zero] at e
    exact zero_ne_one (t.symm.trans (one p mem e))
  · rw [t,abs_of_nonneg (sub hp).1] at e
    linarith

theorem Sweep.triangles {G : Set ℂ} {ρ : ℂ → ℝ} {U B : I → ℂ} {δ : ℝ}
    (s : Sweep G ρ B U δ) :
    AboveSquare G B U δ ∨
      (Crosses (Region (readings ρ B U) (level B U) ∩
        {p | first (B p.2) (U p.1) ∈ G}) (level B U) ∧
       Crosses (Region (readings ρ B U) (level B U) ∩
        {p | second (B p.2) (U p.1) ∈ G}) (level B U)) := by
  have cu := s.cu
  have cb := s.cb
  have cr := s.cont
  have cf : Continuous (readings ρ B U) := by unfold readings probe; fun_prop
  have cd : Continuous (level B U) := by unfold level; fun_prop
  have cg : IsClosed G := by
    rw [show G = {z | ρ z = 0} by ext z; exact (s.zero z).symm]
    exact isClosed_eq cr continuous_const
  have t := barrier _ _ cf cd s.jump s.initial s.ends s.finish
  apply or_iff_not_imp_left.mpr
  intro no
  have nz := mt s.locate no
  constructor
  · refine (t _ (cg.preimage (show Continuous (fun p : Box => first (B p.2) (U p.1))
        by unfold first; fun_prop)) ?_).resolve_left nz
    rintro S _ _ _ _ ⟨p,hp,h⟩
    exact ⟨p,hp,(s.zero _).mp ((probe_coords _ _ _).1.symm.trans h)⟩
  · refine (t _ (cg.preimage (show Continuous (fun p : Box => second (B p.2) (U p.1))
        by unfold second; fun_prop)) ?_).resolve_left nz
    rintro S _ _ _ ⟨p,hp,h⟩ _
    exact ⟨p,hp,(s.zero _).mp ((probe_coords _ _ _).2.symm.trans h)⟩

end SquarePeg.GapDeformation
