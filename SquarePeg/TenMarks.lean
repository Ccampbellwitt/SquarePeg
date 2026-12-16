import SquarePeg.JointRows

/-!
# Ten ordered points on one arc

In the direct square frame let an embedded arc visit D, X, B, C
in this order and miss P. X is on the open side PC. On each of
the three intervening open arcs obtain two more contacts. The
selected times are recorded in the original order on the arc.
-/

noncomputable section
namespace SquarePeg.Six
open Set
open scoped unitInterval

variable {T : Type*} {a b : I}

def cut (a b u : I) : I :=
  ⟨(1-u.val)*a.val + u.val*b.val, by
    have hu := sub_nonneg.mpr u.property.2
    refine ⟨add_nonneg (mul_nonneg hu a.property.1) (mul_nonneg u.property.1 b.property.1),?_⟩
    nlinarith [mul_le_of_le_one_right hu a.property.2,
      mul_le_of_le_one_right u.property.1 b.property.2]⟩

@[simp] theorem cut_start (a b : I) : cut a b 0 = a := by
  ext
  simp [cut]

@[simp] theorem cut_end (a b : I) : cut a b 1 = b := by
  ext
  simp [cut]

theorem cut_mono (h : a < b) : StrictMono (cut a b) := by
  intro x y e
  change x.val < y.val at e
  change a.val < b.val at h
  apply Subtype.mk_lt_mk.mpr
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr e)]

def part (Z : T × I → ℂ) (a b : I) (p : T × I) := Z (p.1,cut a b p.2)

theorem part_cont [MetricSpace T] {Z : T × I → ℂ} (c : Continuous Z) (a b : I) :
    Continuous (part Z a b) := by
  have k : Continuous (cut a b) := by unfold cut; fun_prop
  exact c.comp (continuous_fst.prodMk (k.comp continuous_snd))

def times (a b : I) (z : Marks T) : List I :=
  [0,cut 0 a z.2.1.1,cut 0 a z.2.1.2,a,cut a b z.2.2.1.1,
    cut a b z.2.2.1.2,b,cut b 1 z.2.2.2.1,cut b 1 z.2.2.2.2,1]

private theorem inside {s t : I} (h : a < b) (hs : 0 < s ∧ s < t ∧ t < 1) :
    a < cut a b s ∧ cut a b s < cut a b t ∧ cut a b t < b :=
  ⟨by simpa using cut_mono h hs.1, cut_mono h hs.2.1, by simpa using cut_mono h hs.2.2⟩

theorem Joint.order {A B C : T × I → ℂ} {S : Set (Marks T)} (j : Joint A B C S)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (z : Marks T) (hz : z ∈ S) :
    (times a b z).Pairwise (· < ·) := by
  have x := inside ha (j.first.1 (dx z) (mem_image_of_mem dx hz))
  have y := inside hab (j.second.1 (xb z) (mem_image_of_mem xb hz))
  have w := inside hb (j.third.1 (bc z) (mem_image_of_mem bc hz))
  apply List.Chain.pairwise
  simp only [List.chain_cons]
  exact ⟨x.1,x.2.1,x.2.2,y.1,y.2.1,y.2.2,w.1,w.2.1,w.2.2,.nil⟩

/-- The parameter values a and b can be fixed by parametrizing each
of the three subarcs by its own fraction of the forward gap. -/
theorem ten [MetricSpace T] [CompactSpace T] [ConnectedSpace T]
    {Z : T × I → ℂ} (c : Continuous Z) (inj : ∀ t, Function.Injective (fun u => Z (t,u)))
    (miss : ∀ z, Z z ≠ 0) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {x : T → ℝ} (hx : ∀ t, x t ∈ Ioo 0 1)
    (atD : ∀ t, Z (t,0) = 1 + Complex.I) (atX : ∀ t, Z (t,a) = (x t : ℂ))
    (atB : ∀ t, Z (t,b) = Complex.I) (atC : ∀ t, Z (t,1) = 1) :
    ∃ S : Set (Marks T), IsCompact S ∧ IsConnected S ∧ Prod.fst '' S = univ ∧
      Joint (part Z 0 a) (part Z a b) (part Z b 1) S ∧
      ∀ z ∈ S, (times a b z).Pairwise (· < ·) ∧
        ((times a b z).map (fun u => Z (z.1,u))).Nodup := by
  have dxAvoid (p : T × I) : part Z 0 a p ≠ Complex.I ∧ part Z 0 a p ≠ 1 := by
    have he : cut 0 a p.2 ≤ a := by
      simpa using (cut_mono ha).monotone (show p.2 ≤ 1 from le_top)
    unfold part
    rw [← atB p.1, ← atC p.1]
    exact ⟨(inj p.1).ne (he.trans_lt hab).ne,(inj p.1).ne (he.trans_lt (hab.trans hb)).ne⟩
  have avoid {s t : I} (st : s < t) (ps : 0 < s) (z : T × I) :
      part Z s t z ≠ 0 ∧ part Z s t z ≠ 1 + Complex.I := by
    have e : s ≤ cut s t z.2 := by
      simpa using (cut_mono st).monotone (show (0:I) ≤ z.2 from bot_le)
    unfold part
    exact ⟨miss _,fun h => (ps.trans_le e).ne (inj z.1 ((atD z.1).trans h.symm))⟩
  obtain ⟨S,k,d,full,j⟩ := joint (part_cont c 0 a) (part_cont c a b) (part_cont c b 1) hx
    (by simpa [part] using atD) (by simpa [part] using atX) (by simpa [part] using atX)
    (by simpa [part] using atB) (by simpa [part] using atB) (by simpa [part] using atC)
    dxAvoid (avoid hab ha) (avoid hb (ha.trans hab))
  refine ⟨S,k,d,full,j,fun z hz => ?_⟩
  have ord := j.order ha hab hb z hz
  exact ⟨ord,ord.nodup.map (inj z.1)⟩

end SquarePeg.Six
