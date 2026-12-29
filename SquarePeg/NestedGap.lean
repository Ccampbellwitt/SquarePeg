import SquarePeg.NestedMidpoint

/-! # Preserving the acute gap across shields

Along a ray of slope e in (e*(h-d),y), the gap y-h is constant.
-/
noncomputable section
namespace SquarePeg.Nested
open Set SidePasting Exchange Transport
open Complex (I)

variable {γ : ℝ → ℂ} {a : Sectors γ} {j o : Test} {p q : Plane}
  {K L : Set Plane} {d e g b c : ℝ}

def acuteGap (a : Sectors γ) (j : Test) (p : Plane) : ℝ :=
  reading j a p - base j p

theorem acuteGap_mem (h : Calibrated a) (m : p ∈ live j γ) :
    acuteGap a j p ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨l,r⟩ := (read _ h m).1
  exact ⟨sub_pos.mpr l,by unfold acuteGap; linarith⟩

/-- A connected matching covering every inner child. Both acute marks
advance by exactly the same signed amount. -/
theorem Shields.same_gap (s : Shields (project j a d e K) (project o a d e L))
    (i : Protected j a K) (v : Protected o a L) (sign : e = 1 ∨ e = -1) :
    ∃ S : Set (K × L), Projects S ∧ ∀ z ∈ S,
      acuteGap a j z.1.val = acuteGap a o z.2.val ∧
      e * base j z.1.val < e * base o z.2.val := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp i.compact
  letI : ConnectedSpace K := isConnected_iff_connectedSpace.mp i.connected
  letI : CompactSpace L := isCompact_iff_compactSpace.mp v.compact
  letI : ConnectedSpace L := isConnected_iff_connectedSpace.mp v.connected
  let w : ℂ := ⟨1,e⟩
  have ne : w ≠ 0 := fun t => one_ne_zero (congrArg Complex.re t : (1:ℝ) = 0)
  obtain ⟨S,r,t⟩ := s.ray_hits (w := fun _ => w) continuous_const
    (fun _ => zero_le_one) (fun _ => ne)
  refine ⟨S,r,fun z hz => ?_⟩
  obtain ⟨u,up,eq⟩ := t z hz
  have x := congrArg Complex.re eq
  have y := congrArg Complex.im eq
  simp only [project,w,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_one,sub_zero,add_zero] at x y
  unfold acuteGap
  rcases sign with rfl|rfl <;> constructor <;> linarith

private def hit (γ : ℝ → ℂ) (j : Test) (g t : ℝ) : Prop :=
  (match j with | .F => Test.G.W | _ => Test.G.Z) (γ t) (γ (t+g)) ∈ range γ

private theorem hit_of_live (h : Calibrated a) (w : wing j) (m : p ∈ live j γ)
    (r : acuteGap a j p = g) : hit γ j g (base j p) := by
  have eq : base j p + g = reading j a p := by rw [← r,acuteGap]; ring
  unfold hit
  rw [eq,base_actual _ h,← (read _ h m).2.1]
  rcases w with rfl|rfl
  · refine ⟨p.2,?_⟩
    change γ p.2 = γ p.1 + (1-I)*(γ p.2 + I*(γ p.2-γ p.1)-γ p.1)/2
    linear_combination ((γ p.2-γ p.1)/2)*Complex.I_mul_I
  · refine ⟨p.1,?_⟩
    change γ p.1 = γ p.2 + (1+I)*(γ p.1 + I*(γ p.2-γ p.1)-γ p.2)/2
    linear_combination ((γ p.1-γ p.2)/2)*Complex.I_mul_I

/-- One bound for every family and wall on the same curve and gap. -/
theorem fixed_gap_separation (h : Calibrated a) (miss : ¬ HasCenteredSquare (range γ))
    (hg : g ∈ Ioo (0:ℝ) 1) (b c : ℝ) :
    ∃ η > 0, ∀ {j o : Test} {p q : Plane}, Opposing j o →
      p ∈ live j γ → q ∈ live o γ →
      acuteGap a j p = g → acuteGap a o q = g →
      base j p ∈ Icc b c → base o q ∈ Icc b c →
      η ≤ |base o q - base j p| := by
  let D := (Icc b c ×ˢ Icc b c) ∩
    {z : ℝ × ℝ | hit γ Test.F g z.1 ∧ hit γ Test.E g z.2}
  have cg := h.cont
  have cl := h.compact.isClosed
  have k : IsCompact D := by
    apply (isCompact_Icc.prod isCompact_Icc).inter_right
    simp only [hit,Test.W,Test.Z,setOf_and]
    exact (cl.preimage (by fun_prop)).inter (cl.preimage (by fun_prop))
  obtain ⟨η,ep,low⟩ : ∃ η > 0, ∀ z ∈ D, η ≤ |z.2-z.1| := by
    by_cases non : D.Nonempty
    · obtain ⟨z,hz,m⟩ := k.exists_isMinOn non
        (show Continuous (fun p : ℝ × ℝ => |p.2-p.1|) by fun_prop).continuousOn
      refine ⟨_,abs_pos.mpr (sub_ne_zero.mpr ?_),fun _ hz' => m hz'⟩
      intro eq
      have t := hz.2.2
      rw [eq] at t
      have ne : γ z.1 ≠ γ (z.1+g) := h.ne (by linarith [hg.1]) (by linarith [hg.2])
      exact miss (Test.G.square (mem_range_self _) (mem_range_self _) ne t hz.2.1)
    exact ⟨1,one_pos,fun z hz => (non ⟨z,hz⟩).elim⟩
  refine ⟨η,ep,?_⟩
  intro j o p q w i v u r x y
  have f := hit_of_live h w.product.1 i u
  have t := hit_of_live h w.product.2.1 v r
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact low (_,_) ⟨⟨x,y⟩,f,t⟩
  rw [abs_sub_comm]
  exact low (_,_) ⟨⟨y,x⟩,t,f⟩

/-- Limit pairs in (base, gap) coordinates, separately for each type. -/
def marks (a : Sectors γ) (P : Test → Set Plane) (j : Test) : Set (ℝ × ℝ) :=
  closure ((fun p => (base j p,acuteGap a j p)) '' P j)

def CommonMarks (a : Sectors γ) (P : Test → Set Plane) (b c : ℝ) :=
  ∃ t ∈ Icc b c, ∃ g ∈ Ioo (0 : ℝ) 1,
    (t,g) ∈ marks a P Test.F ∧ (t,g) ∈ marks a P Test.E

/-- Recover both right vertices at exactly the same two distinct marks.
The input families need not contain their limits. -/
theorem CommonMarks.square {P : Test → Set Plane} (m : CommonMarks a P b c)
    (h : Calibrated a) (actual : ∀ j, P j ⊆ live j γ) : HasCenteredSquare (range γ) := by
  have cg := h.cont
  have contacts (j : Test) (w : wing j) :
      marks a P j ⊆ {z : ℝ × ℝ | hit γ j z.2 z.1} := by
    apply closure_minimal
    · rintro _ ⟨p,hp,rfl⟩
      exact hit_of_live h w (actual _ hp) rfl
    rcases w with rfl|rfl <;> simp only [hit,Test.Z,Test.W] <;>
      exact h.compact.isClosed.preimage (by fun_prop)
  obtain ⟨t,_,g,hg,mf,me⟩ := m
  have ne : γ t ≠ γ (t+g) := h.ne (by linarith [hg.1]) (by linarith [hg.2])
  exact Test.G.square (mem_range_self _) (mem_range_self _) ne
    (contacts _ (.inr rfl) me) (contacts _ (.inl rfl) mf)

/-- If only the second acute mark moves, every drop in a compact
positive gap band costs a fixed amount, independently of the wall. -/
theorem drop_separation {P : Test → Set Plane} (miss : ¬ CommonMarks a P b c)
    {δ M : ℝ} (lo : 0 < δ) (hi : M < 1) :
    ∃ η > 0, ∀ {j o : Test} {p q : Plane}, Opposing j o →
      p ∈ P j → q ∈ P o →
      base j p = base o q → base j p ∈ Icc b c →
      acuteGap a j p ∈ Icc δ M → acuteGap a o q ∈ Icc δ M →
      η ≤ |acuteGap a o q - acuteGap a j p| := by
  let D := (Icc b c ×ˢ Icc δ M ×ˢ Icc δ M) ∩ {z : ℝ × ℝ × ℝ |
    (z.1,z.2.1) ∈ marks a P Test.F ∧ (z.1,z.2.2) ∈ marks a P Test.E}
  have cl (j : Test) : IsClosed (marks a P j) := isClosed_closure
  have k : IsCompact D := by
    apply (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
    simp only [setOf_and]
    exact ((cl _).preimage (by fun_prop)).inter ((cl _).preimage (by fun_prop))
  obtain ⟨η,ep,low⟩ : ∃ η > 0, ∀ z ∈ D, η ≤ |z.2.2-z.2.1| := by
    by_cases non : D.Nonempty
    · obtain ⟨z,hz,m⟩ := k.exists_isMinOn non
        (show Continuous (fun p : ℝ × ℝ × ℝ => |p.2.2-p.2.1|) by fun_prop).continuousOn
      refine ⟨_,abs_pos.mpr (sub_ne_zero.mpr ?_),fun _ hz' => m hz'⟩
      intro eq
      have t := hz.2.2
      rw [eq] at t
      exact miss ⟨z.1,hz.1.1,z.2.1,⟨lo.trans_le hz.1.2.1.1,
        hz.1.2.1.2.trans_lt hi⟩,hz.2.1,t⟩
    exact ⟨1,one_pos,fun z hz => (non ⟨z,hz⟩).elim⟩
  refine ⟨η,ep,?_⟩
  intro j o p q w i v eq x u r
  have f : (base j p,acuteGap a j p) ∈ marks a P j := subset_closure ⟨p,i,rfl⟩
  have t : (base o q,acuteGap a o q) ∈ marks a P o := subset_closure ⟨q,v,rfl⟩
  rw [← eq] at t
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact low (_,_,_) ⟨⟨x,u,r⟩,f,t⟩
  rw [abs_sub_comm]
  exact low (_,_,_) ⟨⟨x,r,u⟩,t,f⟩

end SquarePeg.Nested
end
