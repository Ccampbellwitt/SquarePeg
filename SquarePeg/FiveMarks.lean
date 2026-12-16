import SquarePeg.ExteriorZeros

/-! At a return of the prescribed vertical sign, the two support
marks and three square contacts are pairwise distinct. -/
noncomputable section
namespace SquarePeg.Support

def sideSign (rev : Bool) : ℝ := if rev then -1 else 1

theorem five_marks {rev : Bool} {n : Circle} {Q P C X : ℂ}
    (hp : 0 < depth n (P - Q))
    (hc : depth n (C - Q) < 0)
    (hb : depth n (cornerB rev P C - Q) ≤ 0)
    (hx : depth n (X - Q) = depth n (C - Q))
    (above : sideSign rev * (outward n Q C).im < sideSign rev * (outward n Q X).im)
    (line : depth n (P - Q) • outward n Q X = depth n (X - Q) • outward n Q P) :
    [Q,X,C,cornerB rev P C,cornerM rev P C].Nodup ∧
      sideSign rev * (outward n Q P).im < 0 := by
  let d := fun Z => depth n (Z - Q)
  let t := fun Z => sideSign rev * (outward n Q Z).im
  let B := cornerB rev P C
  let M := cornerM rev P C
  change 0 < d P at hp
  change d C < 0 at hc
  change d B ≤ 0 at hb
  change d X = d C at hx
  change t C < t X at above
  have qd : d Q = 0 := by simp [d,depth]
  have qt : t Q = 0 := by simp [t,outward]
  have dm : d M = d C + d B - d P := corner_depth rev n P C Q
  have db : d B = d P + t P - t C := by
    cases rev <;> simp [d,B,t,depth,outward,cornerB,first,second,sideSign,
      add_div,sub_div,mul_div_assoc] <;> ring
  have tb : t B = t P + d C - d P := by
    cases rev <;> simp [d,B,t,depth,outward,cornerB,first,second,sideSign,
      add_div,sub_div,mul_div_assoc] <;> ring
  have ratio : d P * t X = d X * t P := by
    have e := congrArg Complex.im line
    simp only [Complex.smul_im,smul_eq_mul] at e
    unfold d t
    rw [mul_left_comm, e, mul_left_comm]
  have neg : t P < 0 := by
    apply lt_of_not_ge
    intro pos
    have tx : 0 < t X := by linarith
    exact not_le_of_gt (mul_pos hp tx) (ratio.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (hx.trans_le hc.le) pos))
  have nd {A Z : ℂ} (h : d A < d Z) : A ≠ Z := fun e => h.ne (congrArg d e)
  have nt {A Z : ℂ} (h : t A < t Z) : A ≠ Z := fun e => h.ne (congrArg t e)
  refine ⟨?_,neg⟩
  change [Q,X,C,B,M].Nodup
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or,true_and,and_true]
  exact ⟨⟨(nd (show d X < d Q by linarith)).symm,
    (nd (show d C < d Q by linarith)).symm,
    (nt (show t B < t Q by linarith)).symm,
    (nd (show d M < d Q by linarith)).symm⟩,
    ⟨(nt above).symm,(nt (show t B < t X by linarith)).symm,
      (nd (show d M < d X by linarith)).symm⟩,
    ⟨(nt (show t B < t C by linarith)).symm,(nd (show d M < d C by linarith)).symm⟩,
    (nd (show d M < d B by linarith)).symm⟩

end SquarePeg.Support
