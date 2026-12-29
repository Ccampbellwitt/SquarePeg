import SquarePeg.RayTriangle

/-! Quantitative parts of the single-arm alternative. The sign-specific
crossing and the planar separation argument are paper inputs. -/

noncomputable section
namespace SquarePeg.RayTriangle

/-- A triangle spanning both rays is large relative to approximation
error. Here σ is the sine of half their opening angle. -/
theorem separation_budget {σ ε L : ℝ} (sp : 0 < σ) (unit : σ ≤ 1)
    (small : 4096 * ε ≤ σ^2) (chord : σ/2 ≤ L + 2*ε) :
    256*ε ≤ L^2 := by
  have lo : σ/4 ≤ L := by nlinarith
  nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ σ/4) lo 2]

/-- The corresponding estimate for three marks on a single ray.
The imaginary part of each mark is within ε of zero, and the
real part is within ε of its label. -/
theorem same_arm_span {A B C : ℂ} {s t ε : ℝ}
    (turn : C = A + Complex.I * (B-A))
    (a : |A.im| ≤ ε) (b : |B.im| ≤ ε)
    (sa : |A.re-s| ≤ ε) (tc : |C.re-t| ≤ ε) :
    |t-s| ≤ 4*ε := by
  have axis : C.re = A.re - (B.im-A.im) := by simp [turn]; ring
  rw [abs_le] at a b sa tc ⊢
  constructor <;> linarith

/-- At a clean inward cut the two chords from the outer vertex
make an angle less than π/4. Neither outer role can occur there.
We compare determinants with dot products, avoiding inverse trig. -/
theorem no_clean_endpoint {A B C : ℂ}
    (turn : C = A + Complex.I * (B-A)) :
    ¬ (|area (B-A) (C-A)| < proj (B-A) (C-A) ∨
       |area (B-C) (A-C)| < proj (B-C) (A-C)) := by
  have e : proj (B-A) (C-A) = 0 := by simp [turn,proj]; ring
  have d : area (B-C) (A-C) = -proj (B-C) (A-C) := by
    simp [turn,proj,area]; ring
  rw [e,d,abs_neg]
  exact not_or.mpr ⟨not_lt.mpr (abs_nonneg _),not_lt.mpr (le_abs_self _)⟩

/-- A protected family supplying a shorter link at each label
gives a finite succession of adjacent links all the way past the cut.
The conclusion is a relation on actual labels, allowing any extra
conditions to be stored in R. -/
theorem finite_descent {R : ℝ → ℝ → Prop} {δ a b : ℝ} (dp : 0 < δ)
    (step : ∀ x, a ≤ x → x ≤ b → ∃ y, R x y ∧ y ≤ x-δ) :
    ∃ y, y < a ∧ Relation.ReflTransGen R b y := by
  have go (n : ℕ) (x : ℝ) (upper : x ≤ b) (less : x < a + n*δ) :
      ∃ y, y < a ∧ Relation.ReflTransGen R x y := by
    induction n generalizing x with
    | zero => exact ⟨x,by simpa using less,.refl⟩
    | succ n ih =>
      rcases lt_or_ge x a with h|h
      · exact ⟨x,h,.refl⟩
      obtain ⟨z,rel,dz⟩ := step x h upper
      rw [Nat.cast_succ] at less
      obtain ⟨y,hy,tail⟩ := ih z (by linarith) (by linarith)
      exact ⟨y,hy,tail.head rel⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/δ)
  exact go n b le_rfl (by linarith [(div_lt_iff₀ dp).mp hn])

end SquarePeg.RayTriangle
