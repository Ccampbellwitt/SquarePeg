import SquarePeg.ContactPasting

/-!
# Strict crossings at a shared vertex

Measure phases in quarter turns. At an anchor t a role with incoming
level c has outgoing level 5-c. It suffices to use c = 1, 2, 3, 4.
-/

namespace SquarePeg.RoleTransition

open Set Filter Topology

def Axis (c : ℝ) : Prop := c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4

def Gap (δ x y : ℝ) : Prop := x < y ∧ y < x + δ

variable {f : ℝ → ℝ → ℝ} {δ : ℝ}

def InBand (f : ℝ → ℝ → ℝ) (δ : ℝ) (U : Set ℝ) : Set ℝ :=
  {t | ∃ x, Gap δ x t ∧ f x t ∈ U}

def OutBand (f : ℝ → ℝ → ℝ) (δ : ℝ) (U : Set ℝ) : Set ℝ :=
  {t | ∃ y, Gap δ t y ∧ f t y ∈ U}

def Cross (f : ℝ → ℝ → ℝ) (δ t c : ℝ) : Prop :=
  (t ∈ InBand f δ (Iio c) ∧ t ∈ InBand f δ (Ioi c)) ∨
  (t ∈ OutBand f δ (Iio (5-c)) ∧ t ∈ OutBand f δ (Ioi (5-c)))

def Low (f : ℝ → ℝ → ℝ) (δ : ℝ) := InBand f δ (Iio 1) ∩ OutBand f δ (Iio 1)
def High (f : ℝ → ℝ → ℝ) (δ : ℝ) := InBand f δ (Ioi 4) ∩ OutBand f δ (Ioi 4)

def Upper (f : ℝ → ℝ → ℝ) (δ c : ℝ) :=
  (InBand f δ (Ioi c) ∪ OutBand f δ (Ioi (5-c)))ᶜ

def Lower (f : ℝ → ℝ → ℝ) (δ c : ℝ) :=
  (InBand f δ (Iio c) ∪ OutBand f δ (Iio (5-c)))ᶜ

def Regular (f : ℝ → ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ x y, Gap δ x y → ContinuousAt (f x) y ∧ ContinuousAt (fun t => f t y) x

private theorem bands_open (h : Regular f δ) {U : Set ℝ} (ho : IsOpen U) :
    IsOpen (InBand f δ U) ∧ IsOpen (OutBand f δ U) := by
  constructor
  · apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨x,hg,hx⟩
    have hc := (h x t hg).1.preimage_mem_nhds (ho.mem_nhds hx)
    exact mem_of_superset (inter_mem (Ioo_mem_nhds hg.1 hg.2) hc)
      (fun _ hm => ⟨x,hm.1,hm.2⟩)
  · apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨y,hg,hy⟩
    have hc := (h t y hg).2.preimage_mem_nhds (ho.mem_nhds hy)
    have ht : y - δ < t := by linarith [hg.2]
    refine mem_of_superset (inter_mem (Ioo_mem_nhds ht hg.1) hc) ?_
    rintro u ⟨⟨hl,hr⟩,hu⟩
    exact ⟨y,⟨hr,by linarith⟩,hu⟩

private theorem axis_bounds {c : ℝ} (hc : Axis c) : 1 ≤ c ∧ c ≤ 4 := by
  rcases hc with rfl | rfl | rfl | rfl <;> norm_num

private theorem low_upper {t c : ℝ} (hc : Axis c) (ht : t ∈ Low f δ)
    (hm : ¬ Cross f δ t c) : t ∈ Upper f δ c := by
  obtain ⟨⟨x,hx,hl⟩,y,hy,hr⟩ := ht
  have h := axis_bounds hc
  rcases h with ⟨_,_⟩
  change f x t < 1 at hl
  change f t y < 1 at hr
  rintro (hi | ho)
  · exact hm (.inl ⟨⟨x,hx,show f x t < c by linarith⟩,hi⟩)
  · exact hm (.inr ⟨⟨y,hy,show f t y < 5-c by linarith⟩,ho⟩)

private theorem high_lower {t c : ℝ} (hc : Axis c) (ht : t ∈ High f δ)
    (hm : ¬ Cross f δ t c) : t ∈ Lower f δ c := by
  obtain ⟨⟨x,hx,hl⟩,y,hy,hr⟩ := ht
  have h := axis_bounds hc
  rcases h with ⟨_,_⟩
  change 4 < f x t at hl
  change 4 < f t y at hr
  rintro (hi | ho)
  · exact hm (.inl ⟨hi,x,hx,show c < f x t by linarith⟩)
  · exact hm (.inr ⟨ho,y,hy,show 5-c < f t y by linarith⟩)

/-- Whole extreme chords imply density of anchors with matching incoming
and outgoing extremes. Mixed rows and columns are allowed. -/
private theorem dense_anchors (h : Regular f δ)
    (hd : ∀ a b : ℝ, a < b → ∃ x y, a < x ∧ Gap δ x y ∧ y < b ∧
      (f x y < 1 ∨ 4 < f x y))
    (a b : ℝ) (hab : a < b) : ∃ t ∈ Ioo a b, t ∈ Low f δ ∨ t ∈ High f δ := by
  have mix (u : ℝ) (hu : u ∈ Ioo a b) (hl : u ∈ OutBand f δ (Iio 1))
      (hr : u ∈ OutBand f δ (Ioi 4)) :
      ∃ t ∈ Ioo a b, t ∈ Low f δ ∨ t ∈ High f δ := by
    obtain ⟨r,s,hrs,hs⟩ := (isOpen_Ioo.inter
      ((bands_open h isOpen_Iio).2.inter (bands_open h isOpen_Ioi).2)).exists_Ioo_subset
        ⟨u,hu,hl,hr⟩
    obtain ⟨x,y,hx,hg,hy,he⟩ := hd r s hrs
    have h' := hs (show y ∈ Ioo r s from ⟨hx.trans hg.1,hy⟩)
    exact ⟨y,h'.1,he.imp (fun e => ⟨⟨x,hg,e⟩,h'.2.1⟩) (fun e => ⟨⟨x,hg,e⟩,h'.2.2⟩)⟩
  obtain ⟨x,y,hx,hg,hy,he⟩ := hd a b hab
  have hx' : x ∈ Ioo a b := ⟨hx,hg.1.trans hy⟩
  rcases he with he | he
  · obtain ⟨r,s,hrs,hs⟩ :=
      (isOpen_Ioo.inter (bands_open h (isOpen_Iio (a := 1))).2).exists_Ioo_subset
        ⟨x,hx',y,hg,he⟩
    obtain ⟨u,v,hu,hv,hs',e⟩ := hd r s hrs
    have h1 := hs (show u ∈ Ioo r s from ⟨hu,hv.1.trans hs'⟩)
    have h2 := hs (show v ∈ Ioo r s from ⟨hu.trans hv.1,hs'⟩)
    rcases e with e | e
    · exact ⟨v,h2.1,.inl ⟨⟨u,hv,e⟩,h2.2⟩⟩
    · exact mix u h1.1 h1.2 ⟨v,hv,e⟩
  · obtain ⟨r,s,hrs,hs⟩ :=
      (isOpen_Ioo.inter (bands_open h (isOpen_Ioi (a := 4))).2).exists_Ioo_subset
        ⟨x,hx',y,hg,he⟩
    obtain ⟨u,v,hu,hv,hs',e⟩ := hd r s hrs
    have h1 := hs (show u ∈ Ioo r s from ⟨hu,hv.1.trans hs'⟩)
    have h2 := hs (show v ∈ Ioo r s from ⟨hu.trans hv.1,hs'⟩)
    rcases e with e | e
    · exact mix u h1.1 ⟨v,hv,e⟩ h1.2
    · exact ⟨v,h2.1,.inr ⟨⟨u,hv,e⟩,h2.2⟩⟩

private theorem split_boundary {L H : Set ℝ} (hl : IsOpen L) (hh : IsOpen H)
    (sep : ∀ t ∈ L, t ∉ H)
    (dense : ∀ a b : ℝ, a < b → ∃ t ∈ Ioo a b, t ∈ L ∨ t ∈ H)
    {s b : ℝ} (hs : s ∈ L) (hb : b ∈ H) (hsb : s < b) :
    ∃ p, p ∈ closure (Iio p ∩ L) ∧ p ∈ closure (Ioi p ∩ H) := by
  let S := L ∩ Iio b
  have ne : S.Nonempty := ⟨s,hs,hsb⟩
  have bd : BddAbove S := ⟨b,fun _ ht => le_of_lt ht.2⟩
  let p := sSup S
  have pb : p < b := by
    obtain ⟨l,u,⟨hlb,hbu⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hh.mem_nhds hb)
    refine lt_of_le_of_lt (csSup_le ne ?_) hlb
    intro t ht
    exact le_of_not_gt (fun lt => sep t ht.1 (hsub ⟨lt,lt_trans ht.2 hbu⟩))
  refine ⟨p,Metric.mem_closure_iff.mpr ?_,Metric.mem_closure_iff.mpr ?_⟩
  · intro ε he
    obtain ⟨t,ht,hlow⟩ := exists_lt_of_lt_csSup ne (show p-ε < p by linarith)
    obtain ⟨l,u,⟨hlt,htu⟩,hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((hl.inter isOpen_Iio).mem_nhds ht)
    obtain ⟨w,htw,hwu⟩ := exists_between htu
    have htp : t < p := htw.trans_le (le_csSup bd (hsub ⟨hlt.trans htw,hwu⟩))
    refine ⟨t,⟨htp,ht.1⟩,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · intro ε he
    obtain ⟨t,⟨hpt,ht⟩,h⟩ := dense p (min b (p+ε)) (lt_min pb (by linarith))
    obtain ⟨htb,hte⟩ := lt_min_iff.mp ht
    have hn : t ∉ L := fun htL => not_le_of_gt hpt (le_csSup bd ⟨htL,htb⟩)
    refine ⟨t,⟨hpt,h.resolve_left hn⟩,?_⟩
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith

private theorem extract {S : Set ℝ} {F : ℝ → Set ℝ} {p : ℝ} (hp : p ∈ closure S)
    (h : ∀ t ∈ S, ∃ c, Axis c ∧ t ∈ F c) :
    ∃ c, Axis c ∧ p ∈ closure (S ∩ F c) := by
  have hs : S ⊆ (S ∩ F 1) ∪ (S ∩ F 2) ∪ (S ∩ F 3) ∪ (S ∩ F 4) := by
    intro t ht
    obtain ⟨c,hc,hm⟩ := h t ht
    rcases hc with rfl | rfl | rfl | rfl <;> simp [ht,hm]
  have h' := closure_mono hs hp
  rw [closure_union,closure_union,closure_union] at h'
  rcases h' with ((h1 | h2) | h3) | h4
  · exact ⟨1,by simp [Axis],h1⟩
  · exact ⟨2,by simp [Axis],h2⟩
  · exact ⟨3,by simp [Axis],h3⟩
  · exact ⟨4,by simp [Axis],h4⟩

private theorem extreme_samples (hδ : 0 < δ)
    (hs : ∀ x y, Gap δ x y → f x y + 1 ≤ f (x+1) (y+1)) :
    ∃ a b, a < b ∧ a ∈ Low f δ ∧ b ∈ High f δ := by
  have shift (n : ℕ) (x y : ℝ) (hg : Gap δ x y) : f x y + n ≤ f (x+n) (y+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hs (x+n) (y+n) ⟨by linarith [hg.1],by linarith [hg.2]⟩
      rw [Nat.cast_succ, ← add_assoc x, ← add_assoc y]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (|f (-δ/2) 0| + |f 0 (δ/2)| + 5)
  have hi (x y : ℝ) (g : Gap δ x y) (ha : |f x y| + 5 < n) :
      f (x-n) (y-n) < 1 ∧ 4 < f (x+n) (y+n) := by
    have hm := shift n (x-n) (y-n) ⟨by linarith [g.1],by linarith [g.2]⟩
    rw [sub_add_cancel,sub_add_cancel] at hm
    constructor
    · linarith [le_abs_self (f x y)]
    · linarith [shift n x y g,neg_le_abs (f x y)]
  have left := hi (-δ/2) 0 ⟨by linarith,by linarith⟩ (by linarith [abs_nonneg (f 0 (δ/2))])
  have right := hi 0 (δ/2) ⟨by linarith,by linarith⟩ (by linarith [abs_nonneg (f (-δ/2) 0)])
  refine ⟨0-n,0+n,by linarith [abs_nonneg (f 0 (δ/2)),abs_nonneg (f (-δ/2) 0)],?_,?_⟩
  · exact ⟨⟨_,⟨by linarith,by linarith⟩,left.1⟩,⟨_,⟨by linarith,by linarith⟩,right.1⟩⟩
  · exact ⟨⟨_,⟨by linarith,by linarith⟩,left.2⟩,⟨_,⟨by linarith,by linarith⟩,right.2⟩⟩

/-- Either a single anchor passes all four strict tests or a single axis
pins both entire slices. The approximating anchors on each side satisfy
simultaneous one-sided bounds on every incident chord. -/
theorem four_roles_or_pinned (hδ : 0 < δ) (h : Regular f δ)
    (hs : ∀ x y, Gap δ x y → f x y + 1 ≤ f (x+1) (y+1))
    (hd : ∀ a b : ℝ, a < b → ∃ x y, a < x ∧ Gap δ x y ∧ y < b ∧
      (f x y < 1 ∨ 4 < f x y)) :
    (∃ t, ∀ c, Axis c → Cross f δ t c) ∨
    ∃ p c, Axis c ∧ p ∈ closure (Iio p ∩ Upper f δ c) ∧
      p ∈ closure (Ioi p ∩ Lower f δ c) ∧
      (∀ x, Gap δ x p → f x p = c) ∧ ∀ y, Gap δ p y → f p y = 5-c := by
  by_cases all : ∃ t, ∀ c, Axis c → Cross f δ t c
  · exact .inl all
  right
  push_neg at all
  obtain ⟨a,b,hab,ha,hb⟩ := extreme_samples hδ hs
  have sep (t : ℝ) (hl : t ∈ Low f δ) (hr : t ∈ High f δ) : False := by
    obtain ⟨c,hc,hm⟩ := all t
    obtain ⟨x,hx,hv⟩ := hr.1
    change 4 < f x t at hv
    exact low_upper hc hl hm (.inl ⟨x,hx,lt_of_le_of_lt (axis_bounds hc).2 hv⟩)
  have lo := bands_open h (isOpen_Iio (a := 1))
  have hi := bands_open h (isOpen_Ioi (a := 4))
  obtain ⟨p,hL,hH⟩ := split_boundary (lo.1.inter lo.2) (hi.1.inter hi.2)
    sep (dense_anchors h hd) ha hb hab
  obtain ⟨c,hc,hc'⟩ := extract (F := Upper f δ) hL (by
    intro t ht
    obtain ⟨c,hc,hm⟩ := all t
    exact ⟨c,hc,low_upper hc ht.2 hm⟩)
  obtain ⟨d,_,hd'⟩ := extract (F := Lower f δ) hH (by
    intro t ht
    obtain ⟨d,hd,hm⟩ := all t
    exact ⟨d,hd,high_lower hd ht.2 hm⟩)
  have clU : IsClosed (Upper f δ c) :=
    ((bands_open h isOpen_Ioi).1.union (bands_open h isOpen_Ioi).2).isClosed_compl
  have clD : IsClosed (Lower f δ d) :=
    ((bands_open h isOpen_Iio).1.union (bands_open h isOpen_Iio).2).isClosed_compl
  have u : p ∈ Upper f δ c := by
    rw [← clU.closure_eq]
    exact closure_mono inter_subset_right hc'
  have l : p ∈ Lower f δ d := by
    rw [← clD.closure_eq]
    exact closure_mono inter_subset_right hd'
  have col (x) (hg : Gap δ x p) : d ≤ f x p ∧ f x p ≤ c :=
    ⟨le_of_not_gt (fun e => l (.inl ⟨x,hg,e⟩)),le_of_not_gt (fun e => u (.inl ⟨x,hg,e⟩))⟩
  have row (y) (hg : Gap δ p y) : 5-d ≤ f p y ∧ f p y ≤ 5-c :=
    ⟨le_of_not_gt (fun e => l (.inr ⟨y,hg,e⟩)),le_of_not_gt (fun e => u (.inr ⟨y,hg,e⟩))⟩
  have he : d = c := by
    obtain ⟨_,_⟩ := col (p-δ/2) ⟨by linarith,by linarith⟩
    obtain ⟨_,_⟩ := row (p+δ/2) ⟨by linarith,by linarith⟩
    linarith
  subst d
  have lu : (Iio p ∩ Low f δ) ∩ Upper f δ c ⊆ Iio p ∩ Upper f δ c :=
    fun _ ht => ⟨ht.1.1,ht.2⟩
  have hl : (Ioi p ∩ High f δ) ∩ Lower f δ c ⊆ Ioi p ∩ Lower f δ c :=
    fun _ ht => ⟨ht.1.1,ht.2⟩
  exact ⟨p,c,hc,closure_mono lu hc',closure_mono hl hd',
    fun x hg => le_antisymm (col x hg).2 (col x hg).1,
    fun y hg => le_antisymm (row y hg).2 (row y hg).1⟩

/-- The two acute roles use opposite orientations here. -/
def Complementary (f : ℝ → ℝ → ℝ) (δ t : ℝ) : Prop :=
  (t ∈ InBand f δ (Iio 1) ∧ t ∈ InBand f δ (Ioi 1) ∧
    t ∈ OutBand f δ (Iio 2) ∧ t ∈ OutBand f δ (Ioi 2)) ∨
  (t ∈ InBand f δ (Iio 3) ∧ t ∈ InBand f δ (Ioi 3) ∧
    t ∈ OutBand f δ (Iio 4) ∧ t ∈ OutBand f δ (Ioi 4))

/-- A mixed chord rules out the wrong order of the two limiting bounds.
Unlike the four-role alternative, both acute signs on a single slice
are compatible with the failure hypothesis. -/
theorem complementary_or_split (hδ : 0 < δ) (h : Regular f δ)
    (hs : ∀ x y, Gap δ x y → f x y + 1 ≤ f (x+1) (y+1))
    (hd : ∀ a b : ℝ, a < b → ∃ x y, a < x ∧ Gap δ x y ∧ y < b ∧
      (f x y < 1 ∨ 4 < f x y)) :
    (∃ t, Complementary f δ t) ∨
    ∃ p, p ∈ closure (Iio p ∩ (InBand f δ (Ioi 1))ᶜ) ∧
      p ∈ closure (Ioi p ∩ (OutBand f δ (Iio 4))ᶜ) ∧
      (∀ x, Gap δ x p → f x p ≤ 1) ∧ ∀ y, Gap δ p y → 4 ≤ f p y := by
  by_cases pair : ∃ t, Complementary f δ t
  · exact .inl pair
  right
  push_neg at pair
  have low (t) (ht : t ∈ Low f δ) :
      t ∈ (InBand f δ (Ioi 1))ᶜ ∨ t ∈ (OutBand f δ (Ioi 2))ᶜ := by
    by_cases he : t ∈ InBand f δ (Ioi 1)
    · obtain ⟨y,g,hy⟩ := ht.2
      exact .inr (fun ho => pair t (.inl ⟨ht.1,he,⟨y,g,lt_trans hy (show (1 : ℝ) < 2 by norm_num)⟩,ho⟩))
    exact .inl he
  have high (t) (ht : t ∈ High f δ) :
      t ∈ (OutBand f δ (Iio 4))ᶜ ∨ t ∈ (InBand f δ (Iio 3))ᶜ := by
    by_cases he : t ∈ OutBand f δ (Iio 4)
    · obtain ⟨x,g,hx⟩ := ht.1
      exact .inr (fun hi => pair t (.inr ⟨hi,⟨x,g,lt_trans (show (3 : ℝ) < 4 by norm_num) hx⟩,he,ht.2⟩))
    exact .inl he
  have sep (t : ℝ) (hl : t ∈ Low f δ) (hr : t ∈ High f δ) : False := by
    obtain ⟨⟨x,hx,he⟩,y,hy,he'⟩ := hr
    rcases low t hl with h1 | h2
    · exact h1 ⟨x,hx,lt_trans (show (1 : ℝ) < 4 by norm_num) he⟩
    · exact h2 ⟨y,hy,lt_trans (show (2 : ℝ) < 4 by norm_num) he'⟩
  obtain ⟨a,b,hab,ha,hb⟩ := extreme_samples hδ hs
  have lo := bands_open h (isOpen_Iio (a := 1))
  have hi := bands_open h (isOpen_Ioi (a := 4))
  obtain ⟨p,hL,hH⟩ := split_boundary (lo.1.inter lo.2) (hi.1.inter hi.2)
    sep (dense_anchors h hd) ha hb hab
  have left : p ∈ closure (Iio p ∩ (InBand f δ (Ioi 1))ᶜ) ∨
      p ∈ closure (Iio p ∩ (OutBand f δ (Ioi 2))ᶜ) := by
    rw [← mem_union, ← closure_union]
    exact closure_mono (fun t ht =>
      (low t ht.2).imp (fun m => ⟨ht.1,m⟩) (fun m => ⟨ht.1,m⟩)) hL
  have right : p ∈ closure (Ioi p ∩ (OutBand f δ (Iio 4))ᶜ) ∨
      p ∈ closure (Ioi p ∩ (InBand f δ (Iio 3))ᶜ) := by
    rw [← mem_union, ← closure_union]
    exact closure_mono (fun t ht =>
      (high t ht.2).imp (fun m => ⟨ht.1,m⟩) (fun m => ⟨ht.1,m⟩)) hH
  have closedBound {S B : Set ℝ} (ho : IsOpen B) (hm : p ∈ closure (S ∩ Bᶜ)) :
      p ∉ B := closure_minimal inter_subset_right ho.isClosed_compl hm
  have L (hl : p ∈ closure (Iio p ∩ (InBand f δ (Ioi 1))ᶜ)) (x)
      (hg : Gap δ x p) : f x p ≤ 1 :=
    le_of_not_gt fun hv => closedBound (bands_open h isOpen_Ioi).1 hl ⟨x,hg,hv⟩
  have R (hr : p ∈ closure (Ioi p ∩ (OutBand f δ (Iio 4))ᶜ)) (y)
      (hg : Gap δ p y) : 4 ≤ f p y :=
    le_of_not_gt fun hv => closedBound (bands_open h isOpen_Iio).2 hr ⟨y,hg,hv⟩
  rcases left with hl | hl <;> rcases right with hr | hr
  · exact ⟨p,hl,hr,L hl,R hr⟩
  · have hg : Gap δ (p-δ/2) p := ⟨by linarith,by linarith⟩
    exact (closedBound (bands_open h isOpen_Iio).1 hr
      ⟨_,hg,lt_of_le_of_lt (L hl _ hg) (by norm_num)⟩).elim
  · have hg : Gap δ p (p+δ/2) := ⟨by linarith,by linarith⟩
    exact (closedBound (bands_open h isOpen_Ioi).2 hl
      ⟨_,hg,lt_of_lt_of_le (by norm_num) (R hr _ hg)⟩).elim
  · obtain ⟨x,hx,hxp,hx'⟩ := mem_closure_iff.mp hl _ isOpen_Ioi
      (show p-δ/2 < p by linarith)
    obtain ⟨y,hy,hpy,hy'⟩ := mem_closure_iff.mp hr _ isOpen_Iio
      (show p < p+δ/2 by linarith)
    change p-δ/2 < x at hx
    change y < p+δ/2 at hy
    have hg : Gap δ x y := ⟨lt_trans hxp hpy,by linarith⟩
    have le : f x y ≤ 2 := le_of_not_gt (fun he => hx' ⟨y,hg,he⟩)
    exact (hy' ⟨x,hg,lt_of_le_of_lt le (by norm_num)⟩).elim

end SquarePeg.RoleTransition
