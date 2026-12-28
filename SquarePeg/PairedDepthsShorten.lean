import SquarePeg.PairedDepthsTents
/-! A positive path obtained by holding the shift and shortening the gap. -/
noncomputable section
namespace SquarePeg.ArcReturn.PairedDepths
open Set

variable {f g F G : ℝ → ℝ} {T D x h u m : ℝ}

def lowerProfile (F : ℝ → ℝ) (s v m D z : ℝ) : ℝ :=
  F s - F (s-z) + z*v - (1+m)*z^2/2 + D^2/2

theorem profile_derivative (e : ∀ z, HasDerivAt F (f z) z)
    (s v m D z : ℝ) :
    HasDerivAt (lowerProfile F s v m D) (f (s-z)+v-(1+m)*z) z := by
  have idz := hasDerivAt_id' z
  have a := (((e (s-z)).comp z (idz.const_sub s)).const_sub (F s)).add (idz.mul_const v)
  convert (a.sub (((idz.pow 2).const_mul (1+m)).div_const 2)).add_const (D^2/2) using 1
  norm_num
  ring

theorem profile_chord (e : ∀ z, HasDerivAt F (f z) z)
    (lip : ∀ y z, |f y - f z| ≤ |y-z|) (mn : 0 ≤ m)
    (s v D : ℝ) (un : 0 ≤ u) (uh : u ≤ h) :
    (h-u)*lowerProfile F s v m D 0 + u*lowerProfile F s v m D h ≤
      h*lowerProfile F s v m D u := by
  refine lower_chord (profile_derivative e s v m D) ?_ un uh
  intro a b ab
  have i := lip (s-a) (s-b)
  rw [abs_of_nonneg (show 0 ≤ s-a-(s-b) by linarith),abs_le] at i
  dsimp
  linarith [i.1,mul_le_mul_of_nonneg_left ab mn]

theorem profile_lower (e : ∀ z, HasDerivAt G (g z) z)
    (support : ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z)
    (F : ℝ → ℝ) (D : ℝ) (un : 0 ≤ u) (ut : u ≤ T) :
    lowerProfile F (T-D) (g T) m D u ≤ potential F G T (T-u) D := by
  have k := affine_minorant e (g T-m*T) m (show T-u ≤ T by linarith)
    (fun z hz => by linarith [support z ⟨by linarith [hz.1],hz.2⟩])
  unfold lowerProfile potential
  rw [show T-D-u = T-u-D by ring]
  linarith

theorem exit_height_data (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) :
    0 < x ∧ 0 < T-x ∧ f (x-D) ≤ T-x ∧ 2*(T-x)-f (x-D) ≤ T ∧
      (T-x)-f (T-D) ≤ g T := by
  obtain ⟨xp,_⟩ := south_is_real hf hg tp d q.le
  obtain ⟨up,lt⟩ := hg.2 x xp
  unfold axisGap at out
  unfold endGap at q
  exact ⟨xp,by linarith [nonnegative_height hf (x-D)],by linarith,by linarith,by linarith⟩

theorem profile_full (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (e : ∀ z, HasDerivAt F (f z) z) (lip : ∀ y z, |f y - f z| ≤ |y-z|)
    (upper : m ≤ g T/T + 1/50)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) :
    19/1100*(T-x)^2 ≤ lowerProfile F (T-D) (g T) m D (T-x) := by
  obtain ⟨_,hp,bh,depth,ov⟩ := exit_height_data hf hg tp d out q
  have k := full_floor hp tp (nonnegative_height hf (x-D)) bh
    (nonnegative_height hg T) depth upper ov
  have i := endpoint_tents e hf lip (show x-D ≤ T-D by linarith)
  rw [show T-D-(x-D) = T-x by ring] at i
  unfold lowerProfile
  rw [show T-D-(T-x) = x-D by ring]
  unfold armShift at d
  rw [show f (T-D) - f (x-D) = D by linarith] at k
  linarith only [k,i]

/-- A single cut controls every outgoing stationary point and every
intermediate length. No choice of a stationary branch is needed. -/
theorem shortening_estimate (hf : InCone f) (hg : InCone g) (tp : 0 < T)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (lip : ∀ y z, |f y - f z| ≤ |y-z|)
    (mn : 0 ≤ m) (upper : m ≤ g T/T + 1/50)
    (support : ∀ z ∈ Icc 0 T, g T - m*(T-z) ≤ g z)
    (d : armShift f T x D = 0) (out : 0 ≤ axisGap f g T x D)
    (q : endGap f g T x D = 0) (un : 0 ≤ u) (uh : u ≤ T-x) :
    19/1100*u*(T-x) ≤ potential F G T (T-u) D := by
  obtain ⟨xp,hp,_⟩ := exit_height_data hf hg tp d out q
  have k := profile_full hf hg tp e lip upper d out q
  have a := profile_chord e lip mn (T-D) (g T) D un uh
  have b := profile_lower j support F D un (show u ≤ T by linarith)
  have n : 0 ≤ lowerProfile F (T-D) (g T) m D 0 := by
    have l : lowerProfile F (T-D) (g T) m D 0 = D^2/2 := by simp [lowerProfile]
    rw [l]
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [a,mul_le_mul_of_nonneg_left k un,mul_nonneg (sub_nonneg.mpr uh) n,
    mul_le_mul_of_nonneg_left b hp.le]

theorem all_shifts_cut (hf : InCone f) (hg : InCone g) (cg : Continuous g)
    (e : ∀ z, HasDerivAt F (f z) z) (j : ∀ z, HasDerivAt G (g z) z)
    (lip : ∀ y z, |f y - f z| ≤ |y-z|) {S : ℝ} (sp : 0 < S) :
    ∃ T ∈ Ioc 0 S, ∀ x D, armShift f T x D = 0 → 0 ≤ axisGap f g T x D →
      endGap f g T x D = 0 → ∀ u ∈ Ioc 0 (T-x),
        0 < potential F G T (T-u) D ∧ 19/1100*u*(T-x) ≤ potential F G T (T-u) D := by
  obtain ⟨T,hT,m,mn,b,r⟩ := positive_cut hg cg sp
  refine ⟨T,hT,?_⟩
  intro x D d out q u hu
  have k := shortening_estimate hf hg hT.1 e j lip mn b r d out q hu.1.le hu.2
  have up := hu.1
  have hp := lt_of_lt_of_le up hu.2
  exact ⟨lt_of_lt_of_le (by positivity) k,k⟩

end SquarePeg.ArcReturn.PairedDepths
