import SquarePeg.DefectBridge

namespace SquarePeg

theorem positive_cutoff_sequence
    (f g : ℝ → ℝ) (a w s u v : ℕ → ℝ) (e A B : ℝ)
    (he : 0 ≤ e) (he1 : e < 1)
    (hg : ∀ x y, |g x-g y| ≤ e*|x-y|)
    (hw : ∀ n, 0 < w n)
    (hlim : Filter.Tendsto w Filter.atTop (nhds 0))
    (hs : ∀ n, |s n| ≤ e)
    (hcontact : ∀ n, w n=f (a n)-g (a n+s n*w n))
    (hex : ∀ n, ∃ z : ℝ, z=f (a n)-g (a n+s (n+1)*z))
    (hdecomp : ∀ n, s n=u n-v n)
    (hu : ∀ n, u (n+1) ≤ u n)
    (hv : ∀ n, v (n+1) ≤ v n)
    (hA : ∀ n, A ≤ u n) (hB : ∀ n, B ≤ v n) :
    ∃ n, 0 < f (a n)-w (n+1)-g (a n+s (n+1)*w (n+1)) := by
  by_contra! hn
  have hC : 0 ≤ e/(1-e^2) := by
    have hd : 0 < 1-e^2 := by
      nlinarith [mul_pos (sub_pos.mpr he1) (show 0 < 1+e by linarith)]
    exact div_nonneg he (le_of_lt hd)
  apply bv_potential_noncollapse w u v (e/(1-e^2)) A B hC hw hu hv hA hB _ hlim
  intro n
  obtain ⟨z,hz⟩ := hex n
  have h := defect_signed_ratio g (a n) (f (a n)) (s (n+1)) (s n) e z
    (w (n+1)) (w n) he he1 (hs (n+1)) (hs n) hg hz (hcontact n) (hn n) (hw (n+1))
  simpa only [hdecomp] using h

end SquarePeg
