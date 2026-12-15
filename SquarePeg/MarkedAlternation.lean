import Mathlib.Data.Bool.Basic
import Mathlib.Order.Basic

/-! Retaining two specified opposite colors in an alternating quartet. -/
namespace SquarePeg.Exchange

variable {α : Type*} [LinearOrder α]

/-- Four increasing positions in a two-color word. -/
structure AlternatingFour (color : α → Bool) where
  a : α
  b : α
  c : α
  d : α
  ab : a < b
  bc : b < c
  cd : c < d
  diff : color a ≠ color b
  ac : color a = color c
  bd : color b = color d

namespace AlternatingFour

variable {color : α → Bool}

def contains (w : AlternatingFour color) (p : α) : Prop :=
  p = w.a ∨ p = w.b ∨ p = w.c ∨ p = w.d

/-- Replace one position of the chosen color. Both positions of the other
color stay fixed, even if the new position lies outside the original span. -/
theorem insert (w : AlternatingFour color) (p : α) :
    ∃ v : AlternatingFour color, v.contains p ∧
      ∀ q, w.contains q → color q ≠ color p → v.contains q := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,hd,ha,hb⟩ := w
  have h : color p = color a ∨ color p = color b := by
    cases h₁ : color a <;> cases h₂ : color b <;> cases color p <;> simp_all
  rcases h with hp|hp
  · rcases lt_or_ge p b with h|h
    · refine ⟨⟨p,b,c,d,h,hbc,hcd,by rwa [hp],hp.trans ha,hb⟩, Or.inl rfl, ?_⟩
      intro q hq ne
      rcases hq with rfl|rfl|rfl|rfl
      · exact (ne hp.symm).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hbp : b < p := h.lt_of_ne (fun e => hd (hp.symm.trans (congrArg color e.symm)))
    rcases lt_or_ge p d with hpd|hdp
    · refine ⟨⟨a,b,p,d,hab,hbp,hpd,hd,hp.symm,hb⟩,
        Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      intro q hq ne
      rcases hq with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (ne (hp.trans ha).symm).elim
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hdp' : d < p := hdp.lt_of_ne (fun e => hd
      (hp.symm.trans ((congrArg color e.symm).trans hb.symm)))
    refine ⟨⟨b,c,d,p,hbc,hcd,hdp',fun e => hd (ha.trans e.symm),hb,
      (hp.trans ha).symm⟩, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    intro q hq ne
    rcases hq with rfl|rfl|rfl|rfl
    · exact (ne hp.symm).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rcases lt_or_ge c p with h|h
    · refine ⟨⟨a,b,c,p,hab,hbc,h,hd,ha,hp.symm⟩, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
      intro q hq ne
      rcases hq with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact (ne (hp.trans hb).symm).elim
    have hpc : p < c := h.lt_of_ne (fun e => hd
      (ha.trans ((congrArg color e.symm).trans hp)))
    rcases lt_or_ge a p with hap|hpa
    · refine ⟨⟨a,p,c,d,hap,hpc,hcd,by rwa [hp],ha,hp.trans hb⟩,
        Or.inr (Or.inl rfl), ?_⟩
      intro q hq ne
      rcases hq with rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact (ne hp.symm).elim
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have hpa' : p < a := hpa.lt_of_ne (fun e => hd ((congrArg color e.symm).trans hp))
    refine ⟨⟨p,a,b,c,hpa',hab,hbc,fun e => hd (e.symm.trans hp),hp,ha⟩,Or.inl rfl,?_⟩
    intro q hq ne
    rcases hq with rfl|rfl|rfl|rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact (ne (hp.trans hb).symm).elim

end AlternatingFour

theorem marked_alternation (color : α → Bool) (w : AlternatingFour color)
    (p q : α) (hne : color p ≠ color q) :
    ∃ v : AlternatingFour color, v.contains p ∧ v.contains q := by
  obtain ⟨u,hu,_⟩ := w.insert p
  obtain ⟨v,hv,keep⟩ := u.insert q
  exact ⟨v, keep p hu hne, hv⟩

end SquarePeg.Exchange
