import SquarePeg.ComponentHits

/-!
# Two ordered crosscuts at one fixed chord

Use real times for the complementary arc. For a given vertical axis
let d be horizontal displacement into its outward half-plane and u
the height above the prediction. The normalized ray coordinate is
u/(d+|u|). On the closed half-plane it reaches ±1 exactly on the
two vertical half-axes. No first-hit times or transverse hits are used.
-/

noncomputable section
namespace SquarePeg.Fan
open Set

/-- Parameter interval from a lower hit to an upper hit, in either
orientation. Both endpoints are on the axis, the interior is strict. -/
def Crosscut (S : Set ℝ) (d u : ℝ → ℝ) (a b : ℝ) : Prop :=
  uIcc a b ⊆ S ∧ d a = 0 ∧ u a < 0 ∧ d b = 0 ∧ 0 < u b ∧
  ∀ r ∈ uIcc a b, r ≠ a → r ≠ b → 0 < d r

def angle (d u : ℝ → ℝ) (z : ℝ) := u z / (d z + |u z|)

private theorem trim {S : Set ℝ} (hs : IsCompact S) (hc : IsConnected S)
    {d u : ℝ → ℝ} (hd : Continuous d) (hu : Continuous u)
    (out : ∀ z ∈ S, 0 ≤ d z) (miss : ∀ z ∈ S, d z = 0 → u z ≠ 0)
    (lo : -1 ∈ angle d u '' S) (hi : 1 ∈ angle d u '' S) :
    ∃ a b, Crosscut S d u a b := by
  have pos (z) (hz : z ∈ S) : 0 < d z + |u z| := by
    rcases (out z hz).eq_or_lt with h | h
    · exact add_pos_of_nonneg_of_pos h.le (abs_pos.mpr (miss z hz h.symm))
    · exact add_pos_of_pos_of_nonneg h (abs_nonneg _)
  let L := S ∩ {x | d x = 0} ∩ {x | u x ≤ 0}
  let U := S ∩ {x | d x = 0} ∩ {x | 0 ≤ u x}
  have hL : IsCompact L :=
    (hs.inter_right (isClosed_eq hd continuous_const)).inter_right (isClosed_le hu continuous_const)
  have hU : IsCompact U :=
    (hs.inter_right (isClosed_eq hd continuous_const)).inter_right (isClosed_le continuous_const hu)
  have neL : L.Nonempty := by
    obtain ⟨z,hz,e⟩ := lo
    have h := (div_eq_iff (pos z hz).ne').mp e
    exact ⟨z,⟨hz,by change d z = 0; linarith [out z hz,neg_le_abs (u z)]⟩,
      by change u z ≤ 0; linarith [pos z hz]⟩
  have neU : U.Nonempty := by
    obtain ⟨z,hz,e⟩ := hi
    have h := (div_eq_iff (pos z hz).ne').mp e
    exact ⟨z,⟨hz,by change d z = 0; linarith [out z hz,le_abs_self (u z)]⟩,
      by change 0 ≤ u z; linarith [pos z hz]⟩
  obtain ⟨⟨a,b⟩,⟨⟨⟨ha,da⟩,ua⟩,⟨⟨hb,db⟩,ub⟩⟩,minim⟩ :=
    (hL.prod hU).exists_isMinOn (neL.prod neU)
      (show Continuous (fun p : ℝ × ℝ => |p.1 - p.2|) from
        (continuous_fst.sub continuous_snd).abs).continuousOn
  have sub := hc.isPreconnected.ordConnected.uIcc_subset ha hb
  refine ⟨a,b,sub,da,lt_of_le_of_ne ua (miss a ha da),db,
    lt_of_le_of_ne ub (miss b hb db).symm,?_⟩
  intro r hr hra hrb
  have mem := sub hr
  apply lt_of_le_of_ne (out r mem)
  intro he
  have short : |a - r| < |a - b| ∧ |r - b| < |a - b| := by
    rcases mem_uIcc.mp hr with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr (h.1.trans h.2)),
        abs_of_nonpos (sub_nonpos.mpr h.2)]
      constructor <;> linarith [lt_of_le_of_ne h.1 hra.symm,lt_of_le_of_ne h.2 hrb]
    · rw [abs_of_nonneg (sub_nonneg.mpr h.2),abs_of_nonneg (sub_nonneg.mpr (h.1.trans h.2)),
        abs_of_nonneg (sub_nonneg.mpr h.1)]
      constructor <;> linarith [lt_of_le_of_ne h.1 hrb.symm,lt_of_le_of_ne h.2 hra]
  rcases le_total 0 (u r) with h | h
  · exact not_le.mpr short.1 (minim (show (a,r) ∈ L ×ˢ U from
      ⟨⟨⟨ha,da⟩,ua⟩,⟨⟨mem,he.symm⟩,h⟩⟩))
  · exact not_le.mpr short.2 (minim (show (r,b) ∈ L ×ˢ U from
      ⟨⟨⟨mem,he.symm⟩,h⟩,⟨⟨hb,db⟩,ub⟩⟩))

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Compact connected covers for arbitrary finite collections of open
direction tests suffice to obtain a single component also hitting both
vertical limits. The tests may be specified in pairs. -/
theorem closed_directions (F : X → ℝ × ℝ) (hf : Continuous F)
    (tests : ∀ s : Finset (↥(Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1)),
      ∃ T : Set X, IsConnected T ∧ ∀ p ∈ s, p.val ∈ F '' T) :
    ∃ T : Set X, IsCompact T ∧ IsConnected T ∧
      Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 ⊆ F '' T := by
  let D := Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1
  let E := fun p : D => {x | F x = p.val}
  have fin (s : Finset ↥D) : ∃ x, ∀ p ∈ s, (connectedComponent x ∩ E p).Nonempty := by
    obtain ⟨T,ct,im⟩ := tests s
    obtain ⟨x,hx⟩ := ct.nonempty
    refine ⟨x,fun p hp => ?_⟩
    obtain ⟨y,hy,eq⟩ := im p hp
    exact ⟨y,ct.subset_connectedComponent hx hy,eq⟩
  obtain ⟨x,hx⟩ := Exchange.component_hits E (fun _ => isClosed_eq hf continuous_const) fin
  refine ⟨connectedComponent x,isClosed_connectedComponent.isCompact,
    isConnected_connectedComponent,?_⟩
  rw [← closure_Ioo (show (-1:ℝ) ≠ 1 by norm_num),← closure_prod_eq]
  apply closure_minimal _ (isClosed_connectedComponent.isCompact.image hf).isClosed
  intro p hp
  obtain ⟨y,hy,eq⟩ := hx ⟨p,hp⟩
  exact ⟨y,hy,eq⟩

/-- On the same chord, obtain two ordered subintervals with strict
half-plane interiors. The continuous coordinates a,b are times of the
two marks. Set d = -Re γ, e = Re γ - 1 and u = Im γ + 1 in the
normalization B=0, M=1. The finite coverage hypothesis uses only open
directions and need not give a continuous selection. -/
theorem ordered_crosscuts (a b : X → ℝ) (ca : Continuous a) (cb : Continuous b)
    (d e u : ℝ → ℝ) (hd : Continuous d) (he : Continuous e) (hu : Continuous u)
    (sep : ∀ t, 0 ≤ d t → e t < 0)
    (ord : ∀ x, a x < b x)
    (left : ∀ x, 0 ≤ d (a x)) (right : ∀ x, 0 ≤ e (b x))
    (missL : ∀ x, d (a x) = 0 → u (a x) ≠ 0)
    (missR : ∀ x, e (b x) = 0 → u (b x) ≠ 0)
    (tests : ∀ s : Finset (↥(Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1)),
      ∃ T : Set X, IsConnected T ∧ ∀ p ∈ s,
        p.val ∈ (fun x => (angle d u (a x), angle e u (b x))) '' T) :
    ∃ A B C D : ℝ, Crosscut (range a) d u A B ∧ Crosscut (range b) e u C D ∧
      ∀ r ∈ uIcc A B, ∀ s ∈ uIcc C D, r < s := by
  have cont (v w : X → ℝ) (cv : Continuous v) (cw : Continuous w)
      (nn : ∀ x, 0 ≤ v x) (nz : ∀ x, v x = 0 → w x ≠ 0) :
      Continuous (fun x => w x / (v x + |w x|)) := by
    apply cw.div (cv.add cw.abs)
    intro x
    rcases (nn x).eq_or_lt with h | h
    · exact (add_pos_of_nonneg_of_pos h.le (abs_pos.mpr (nz x h.symm))).ne'
    · exact (add_pos_of_pos_of_nonneg h (abs_nonneg _)).ne'
  let F := fun x => (angle d u (a x),angle e u (b x))
  have hf : Continuous F := (cont _ _ (hd.comp ca) (hu.comp ca) left missL).prodMk
    (cont _ _ (he.comp cb) (hu.comp cb) right missR)
  obtain ⟨T,kt,ct,full⟩ := closed_directions F hf tests
  have lo : ((-1:ℝ),(-1:ℝ)) ∈ F '' T := full (by simp)
  have hi : ((1:ℝ),(1:ℝ)) ∈ F '' T := full (by simp)
  obtain ⟨x,hx,ex⟩ := lo
  obtain ⟨y,hy,ey⟩ := hi
  have c₁ := ct.image a ca.continuousOn
  have c₂ := ct.image b cb.continuousOn
  obtain ⟨A,B,hL⟩ := trim (kt.image ca) c₁ hd hu
    (by rintro _ ⟨z,_,rfl⟩; exact left z) (by rintro _ ⟨z,_,rfl⟩; exact missL z)
    ⟨a x,mem_image_of_mem a hx,congrArg Prod.fst ex⟩
    ⟨a y,mem_image_of_mem a hy,congrArg Prod.fst ey⟩
  obtain ⟨C,D,hR⟩ := trim (kt.image cb) c₂ he hu
    (by rintro _ ⟨z,_,rfl⟩; exact right z) (by rintro _ ⟨z,_,rfl⟩; exact missR z)
    ⟨b x,mem_image_of_mem b hx,congrArg Prod.snd ex⟩
    ⟨b y,mem_image_of_mem b hy,congrArg Prod.snd ey⟩
  refine ⟨A,B,C,D,⟨hL.1.trans (image_subset_range _ _),hL.2⟩,
    ⟨hR.1.trans (image_subset_range _ _),hR.2⟩,?_⟩
  intro r hr s hs
  obtain ⟨z,hz,rfl⟩ := hL.1 hr
  apply lt_of_not_ge
  intro h
  have cross := c₂.isPreconnected.ordConnected.out (hR.1 hs) (mem_image_of_mem b hz)
    (show a z ∈ Icc s (b z) from ⟨h,(ord z).le⟩)
  obtain ⟨w,_,eq⟩ := cross
  exact not_lt_of_ge (right w) (eq.symm ▸ sep (a z) (left z))

end SquarePeg.Fan
