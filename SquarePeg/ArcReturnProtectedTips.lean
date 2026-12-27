import SquarePeg.ArcReturnTipSweep

/-! Repeated targets are allowed. One compact sweep handles every compact
collection avoiding repetitions at its two tips. -/
noncomputable section
namespace SquarePeg.ArcReturn
open Set Real
open scoped unitInterval

abbrev Marks := Circle × Circle × Circle

def SparseAt (u : Circle) (m : Marks) :=
  (m.1 = u → m.2.1 ≠ u) ∧ (m.1 = u → m.2.2 ≠ u) ∧ (m.2.1 = u → m.2.2 ≠ u)

def Away (u : Circle × Circle) (m : Marks) := SparseAt u.1 m ∧ SparseAt u.2 m

def gauge (p : MarkData) (m : Marks) := monitor p.1.2 p.1.1 m.1 m.2.1 m.2.2

theorem sparse_left {z : Circle} {m : Marks} (s : SparseAt z m) :
    monitor z 0 m.1 m.2.1 m.2.2 < 0 := by
  have f (x : Circle) : reading z 0 x = 0 → x = z := by
    rw [reading_zero,rot_zero,or_self]; exact id
  exact rankMid_neg (reading_left _ _) (reading_left _ _) (reading_left _ _)
    (fun h k => s.1 (f _ h) (f _ k)) (fun h k => s.2.1 (f _ h) (f _ k))
    (fun h k => s.2.2 (f _ h) (f _ k))

theorem sparse_right {z : Circle} {m : Marks} (s : SparseAt z m) :
    0 < monitor z 1 m.1 m.2.1 m.2.2 := by
  unfold monitor
  rw [reading_right,reading_right,reading_right,rankMid_flip]
  exact neg_pos.mpr (sparse_left s)

variable {γ : Circle → ℂ} {ρ : ℂ → ℝ}
    {inside dir : Bool} {u : Circle × Circle} {D : Set Marks}

theorem sweep_for_compact (ends : Tips γ ρ inside u)
    (cd : IsCompact D) (safe : ∀ m ∈ D, Away u m) :
    ∃ (b : Bool) (S : Set MarkData), IsCompact S ∧ IsConnected S ∧
      (∀ p ∈ S, Good γ ρ inside b p) ∧
      ∃ l ∈ S, ∃ r ∈ S, ∀ m ∈ D, gauge l m < 0 ∧ 0 < gauge r m := by
  let R := ℝ × Circle × Circle
  let F := fun p : R × Marks =>
    monitor p.1.2.1 p.1.1 p.2.1 p.2.2.1 p.2.2.2
  let G := fun p : R × Marks =>
    monitor p.1.2.2 (1-p.1.1) p.2.1 p.2.2.1 p.2.2.2
  have cf : Continuous F := monitor_cont (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
    (continuous_fst.comp (continuous_snd.comp continuous_fst))
    (continuous_fst.comp continuous_fst)
  have cg : Continuous G := monitor_cont (continuous_fst.comp continuous_snd)
    (continuous_fst.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_snd))
    (continuous_snd.comp (continuous_snd.comp continuous_fst))
    (continuous_const.sub (continuous_fst.comp continuous_fst))
  let e : R := (0,u)
  have h : ({e} : Set R) ×ˢ D ⊆ {p | F p < 0} ∩ {p | 0 < G p} := by
    rintro ⟨v,m⟩ ⟨he,hm⟩
    change v = e at he
    subst v
    refine ⟨sparse_left (safe m hm).1,?_⟩
    change 0 < monitor u.2 (1-0) m.1 m.2.1 m.2.2
    rw [sub_zero]
    exact sparse_right (safe m hm).2
  obtain ⟨A,B,oa,_,ea,db,ok⟩ := generalized_tube_lemma isCompact_singleton cd
    ((isOpen_lt cf continuous_const).inter (isOpen_lt continuous_const cg)) h
  obtain ⟨δ,dp,ball⟩ := Metric.isOpen_iff.mp oa e (ea (mem_singleton e))
  obtain ⟨t,v,dep,b,S,cs,con,all,⟨j,hj⟩,⟨k,hk⟩⟩ := ends δ dp
  exact ⟨b,S,cs,con,all,_,hj,_,hk,fun m hm => ok (show ((t,v),m) ∈ A ×ˢ B from
    ⟨ball dep,db hm⟩)⟩

def strength (γ : Circle → ℂ) (ρ : ℂ → ℝ) (p : MarkData) : ℝ :=
  min ‖finish γ p - start γ p‖ |ρ (fourth (start γ p) (finish γ p))|

theorem strength_c (c : Continuous γ) (cr : Continuous ρ) : Continuous (strength γ ρ) := by
  have ca : Continuous fun p : MarkData => p.1.2 := continuous_snd.comp continuous_fst
  have a : Continuous (start γ) := c.comp ca
  have b : Continuous (finish γ) := c.comp (rot_c ca (continuous_fst.comp continuous_fst))
  exact (b.sub a).norm.min (cr.comp (b.add (continuous_const.mul (b.sub a)))).abs

theorem strength_pos (inj : Function.Injective γ) {p : MarkData}
    (g : Good γ ρ inside dir p) : 0 < strength γ ρ p := by
  refine lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (rot_ne _ g.1)))) ?_
  have h := (good_data g).2
  apply abs_pos.mpr
  split at h
  · exact h.ne'
  exact h.ne

def Ready (γ : Circle → ℂ) (ρ : ℂ → ℝ) (inside dir : Bool) (D : Set Marks)
    (S : Set MarkData) (d : ℝ) :=
  IsCompact S ∧ IsConnected S ∧ 0 < d ∧
  (∀ p ∈ S, Good γ ρ inside dir p ∧ d ≤ strength γ ρ p) ∧
  (∃ l ∈ S, ∃ r ∈ S, ∀ m ∈ D, gauge l m < 0 ∧ 0 < gauge r m)

theorem prepare_sweep (c : Continuous γ) (inj : Function.Injective γ) (cr : Continuous ρ)
    (ends : Tips γ ρ inside u) (cd : IsCompact D) (safe : ∀ m ∈ D, Away u m) :
    ∃ b S d, Ready γ ρ inside b D S d := by
  obtain ⟨b,S,cs,con,all,signs⟩ := sweep_for_compact ends cd safe
  obtain ⟨p,hp,best⟩ := cs.exists_isMinOn con.nonempty (strength_c c cr).continuousOn
  exact ⟨b,S,_,cs,con,strength_pos inj (all p hp),fun q hq => ⟨all q hq,best hq⟩,signs⟩

variable {S : Set MarkData} {d : ℝ}
    {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]

theorem match_on_ready (r : Ready γ ρ inside dir D S d)
    {f : X → Marks} (cf : Continuous f) (into : ∀ x, f x ∈ D) :
    ∃ K : Set (X × MarkData), IsCompact K ∧ IsConnected K ∧
      (∀ p ∈ K, p.2 ∈ S ∧ gauge p.2 (f p.1) = 0) ∧ ∀ x, ∃ p, (x,p) ∈ K := by
  obtain ⟨cs,cn,_,_,l,hl,v,hv,signs⟩ := r
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp cs
  haveI : ConnectedSpace S := isConnected_iff_connectedSpace.mp cn
  let G := fun p : X × S => gauge p.2.val (f p.1)
  have cm := cf.comp (continuous_fst (X := X) (Y := S))
  have csd : Continuous fun p : X × S => p.2.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  have cg : Continuous G := monitor_cont (continuous_fst.comp cm)
    (continuous_fst.comp (continuous_snd.comp cm)) (continuous_snd.comp (continuous_snd.comp cm))
    (continuous_snd.comp csd) (continuous_fst.comp csd)
  obtain ⟨L,cl,nl,hit,onto⟩ := Exchange.continuum_projection G cg ⟨l,hl⟩ ⟨v,hv⟩
    (fun x => (signs _ (into x)).1) (fun x => (signs _ (into x)).2)
  let j := fun p : X × S => (p.1,p.2.val)
  have cj : Continuous j := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  refine ⟨j '' L,cl.image cj,nl.image _ cj.continuousOn,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨p.2.property,hit p hp⟩
  intro x
  obtain ⟨p,ph⟩ := onto x
  exact ⟨_,(x,p),ph,rfl⟩

end SquarePeg.ArcReturn
