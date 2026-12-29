import SquarePeg.FluxBridge

/-! Opposite partitions of one initial face. -/

noncomputable section
namespace SquarePeg.FluxBridge
open Set Grid DiagonalMeans Filter
open scoped unitInterval

private theorem opposite {a b c d : ℝ} (ac : 0 < a*c) (bd : 0 < b*d) (cd : c*d < 0) :
    a*b < 0 := by
  have e : 0 < (a*b)*(c*d) := by rw [mul_mul_mul_comm]; exact mul_pos ac bd
  exact neg_of_mul_pos_left e cd.le

theorem sum_flux (G H : Cube → ℂ) (a b : Cube → ℝ)
    (cg : Continuous G) (ca : Continuous a) (cb : Continuous b)
    (same : ∀ p, G (0,p) = H (0,p))
    (inside : ∀ p, G (0,p) = 0 → Inside p)
    (opp : ∀ p, G (0,p) = 0 → a (0,p) * b (0,p) < 0) :
    ∀ᶠ n : ℕ in atTop, maskedFaceFlux G a n 0 + maskedFaceFlux H b n 0 =
      circulation (BoxWinding.initial G) := by
  let T : Cube → Cube := fun x : Cube => (0,x.2)
  let F := G ∘ T
  let h := fun x => min (a (T x) * b (T x)) 0
  have ct : Continuous T := continuous_const.prodMk continuous_snd
  have cf : Continuous F := cg.comp ct
  have ch : Continuous h := ((ca.comp ct).mul (cb.comp ct)).min continuous_const
  have nz (x) (e : F x = 0) : Inside x.2 := inside _ e
  have sep (x) (e : F x = 0) : h x ≠ 0 :=
    ne_of_lt ((min_le_left _ _).trans_lt (opp x.2 e))
  filter_upwards [masked_cube_flux cf ch nz sep,BoxWinding.initial_sum cf nz,
    eventually_gt_atTop (0:ℕ)] with n hn he hp
  change _ = circulation (BoxWinding.initial F)
  rw [← he]
  have tot : (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, faceCurl F n 0 j k) =
      BoxWinding.gridSum F n := initial_face_sum F hp
  rw [← tot]
  unfold maskedFaceFlux
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have c : faceCurl H n 0 j k = faceCurl F n 0 j k := by
    simp only [faceCurl,← same,F,Function.comp_apply,T]
  rw [c,show faceCurl G n 0 j k = faceCurl F n 0 j k from rfl]
  by_cases e : faceCurl F n 0 j k = 0
  · simp [e]
  have l := hn.2 0 j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) e
  have ov : a (0,node n j,node n k) * b (0,node n j,node n k) < 0 := by
    by_contra! s
    exact l (min_eq_right s)
  rcases mul_neg_iff.mp ov with ⟨u,v⟩|⟨u,v⟩
  · rw [if_neg u.asymm,if_pos v,one_mul,zero_mul,zero_add]
  · rw [if_pos u,if_neg v.asymm,one_mul,zero_mul,add_zero]

theorem no_partition (G H : Cube → ℂ) (a b : Cube → ℝ)
    (cg : Continuous G) (ch : Continuous H) (ca : Continuous a) (cb : Continuous b)
    (same : ∀ p, G (0,p) = H (0,p))
    (inside : ∀ p, G (0,p) = 0 → Inside p)
    (opp : ∀ p, G (0,p) = 0 → a (0,p) * b (0,p) < 0)
    (sa : ∀ x, G x = 0 → a x ≠ 0) (sb : ∀ x, H x = 0 → b x ≠ 0)
    (oa : ∀ x, G x = 0 → Outer x → 0 < a x)
    (ob : ∀ x, H x = 0 → Outer x → 0 < b x) :
    circulation (BoxWinding.initial G) = 0 := by
  obtain ⟨k,ck,sk,zk⟩ := local_zero G a cg ca inside sa oa
  obtain ⟨l,cl,sl,zl⟩ := local_zero H b ch cb
    (fun p hp => inside p ((same p).trans hp)) sb ob
  have eq := sum_flux G H k l cg ck cl same inside
    (fun p e => opposite (sk p e) (sl p ((same p).symm.trans e)) (opp p e))
  obtain ⟨n,x,y,z⟩ := (eq.and (zk.and zl)).exists
  rw [← x,y,z,zero_add]

end SquarePeg.FluxBridge
