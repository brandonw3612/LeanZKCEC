import LeanZKCEC.Protocol.Ideal

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

section P4

variable {F : Type*} [Field F] [Fintype F]

def Params.forbidVars (P : Params F) : VarSet :=
  P.I.Φpub.vars \ P.I.ioVars

def Params.forbidLits (P : Params F) : LitSet :=
  varLits P.forbidVars

noncomputable def Params.forbidPoly (P : Params F) : Polynomial F :=
  clausePoly P.enc P.forbidLits

theorem Params.forbidPoly_ne_zero (P : Params F) :
  P.forbidPoly ≠ 0 :=
  clausePoly_ne_zero

theorem Params.forbidPoly_natDegree (P : Params F) :
  P.forbidPoly.natDegree = P.forbidLits.card :=
  clausePoly_natDegree

theorem Params.forbidLits_in_domain (P : Params F) :
  P.forbidLits ⊆ P.litDomain :=
  P.forbid_in_domain

theorem Params.forbidLits_card (P : Params F) :
  P.forbidLits.card = 2 * P.forbidVars.card := by
  unfold Params.forbidLits varLits
  rw [Finset.card_biUnion]
  · have h_each : ∀ v ∈ P.forbidVars,
                    Finset.card (α := Literal) {⟨v, true⟩, ⟨v, false⟩} = 2 := by simp
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
    rcases hl₁ with rfl | rfl <;>
    rcases hl₂ with h | h <;>
    cases h <;>
    exact hne rfl

structure P4ClauseWitness (F : Type*) [Semiring F] where
  u : Polynomial F
  v : Polynomial F

structure P4Witness (F : Type*) [Semiring F] where
  clauses : List (P4ClauseWitness F)

def P4ClauseDegOK (P : Params F) (c : Clause) (w : P4ClauseWitness F) : Prop :=
  w.u.natDegree + c.card ≤ P.degBound ∧
  w.v.natDegree + P.forbidLits.card ≤ P.degBound

def P4ClauseEval (P : Params F) (c : Clause) (w : P4ClauseWitness F) (χ : F) : Prop :=
  BezoutEval (clausePoly P.enc c) P.forbidPoly w.u w.v χ

def P4DegOK (P : Params F) (secClauses : List Clause) (wit : P4Witness F) : Prop :=
  List.Forall₂ (P4ClauseDegOK P) secClauses wit.clauses

def P4Eval (P : Params F) (secClauses : List Clause) (wit : P4Witness F) (χ : F) : Prop :=
  List.Forall₂ (fun c w => P4ClauseEval P c w χ) secClauses wit.clauses

def P4Verify (P : Params F) (secClauses : List Clause) (wit : P4Witness F) (χ : F) : Prop :=
  P4DegOK P secClauses wit ∧ P4Eval P secClauses wit χ

private theorem exists_forall₂_of_forall {α β : Type*} {R : α → β → Prop} :
  ∀ {xs : List α}, (∀ {x}, x ∈ xs → ∃ y, R x y) → ∃ ys : List β, List.Forall₂ R xs ys
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | x :: xs, h => by
    have h_y : ∃ y, R x y := by
      apply h
      simp
    obtain ⟨y, hy⟩ := h_y
    have h_ys : ∃ ys : List β, List.Forall₂ R xs ys := by
      apply exists_forall₂_of_forall
      intro x' hx'
      apply h
      simp [hx']
    obtain ⟨ys, hys⟩ := h_ys
    use y :: ys
    simp [hy, hys]

theorem exists_p4Witness_of_isolated
  (P : Params F) (secClauses : List Clause)
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_deg : ∀ {c}, c ∈ secClauses → c.card + P.forbidLits.card ≤ P.degBound)
  (h_iso : CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars) :
  ∃ wit : P4Witness F, ∀ {χ : F}, P4Verify P secClauses wit χ := by
  have h_sec_dom : ∀ {c}, c ∈ secClauses.toFinset → c ⊆ P.litDomain := by
    intro c hc
    exact h_dom (List.mem_toFinset.mp hc)
  have h_cop : PolyIsolatedCoprime P.enc secClauses.toFinset P.forbidVars := by
    apply polyIsolatedCoprime_of_isolated
    · exact P.enc_injOn
    · intro c hc
      exact h_sec_dom hc
    · exact P.forbidLits_in_domain
    · exact h_iso
  have h_each : ∀ {c}, c ∈ secClauses →
                       ∃ w : P4ClauseWitness F,
                         P4ClauseDegOK P c w ∧
                         ∀ {χ : F}, P4ClauseEval P c w χ := by
    intro c hc
    have hc_cop : IsCoprime (clausePoly P.enc c) P.forbidPoly :=
      h_cop c (List.mem_toFinset.mpr hc)
    obtain ⟨u, v, h_wit, hu_deg, hv_deg⟩ :=
      exists_bezout_natDegree_le P.forbidPoly_ne_zero hc_cop
    rw [P.forbidPoly_natDegree] at hu_deg
    rw [clausePoly_natDegree] at hv_deg
    have hc_deg := h_deg hc
    use ⟨u, v⟩
    constructor
    · simp [P4ClauseDegOK]
      omega
    · intro χ
      exact h_wit.eval
  obtain ⟨ws, hws⟩ := exists_forall₂_of_forall h_each
  use ⟨ws⟩
  intro x'
  constructor <;> (
    apply hws.imp
    intro a b h
  )
  · exact h.left
  · exact h.right

theorem p4_complete
  {P : Params F} {secClauses : List Clause}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_deg : ∀ {c}, c ∈ secClauses → c.card + P.forbidLits.card ≤ P.degBound)
  (h_iso : CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars) :
  ∃ wit : P4Witness F, prob (P4Verify P secClauses wit) = 1 := by
  have h_wit : ∃ wit : P4Witness F, ∀ {χ : F}, P4Verify P secClauses wit χ := by
    apply exists_p4Witness_of_isolated
    · exact h_dom
    · exact h_deg
    · exact h_iso
  obtain ⟨wit, hwit⟩ := h_wit
  use wit
  unfold prob
  apply prob_of_forall
  intro χ
  exact hwit

theorem isolated_of_p4_prob_gt
  {P : Params F} {secClauses : List Clause} {wit : P4Witness F}
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (P4Verify P secClauses wit)) :
  CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars := by
  obtain ⟨_, h_deg, _⟩ := exists_of_prob_gt h_prob
  apply PolyIsolatedCoprime.isolated (enc := P.enc)
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hc)
  have hi_w : i < wit.clauses.length := h_deg.length_eq ▸ hi
  obtain ⟨hd_u, hd_v⟩ := h_deg.get hi hi_w
  apply isCoprime_of_prob_gt h_prob (u := wit.clauses[i].u) (v := wit.clauses[i].v)
  · rw [clausePoly_natDegree]
    exact hd_u
  · rw [clausePoly_natDegree]
    exact hd_v
  · exact fun χ hχ => hχ.right.get hi hi_w

theorem p4_sound
  {P : Params F} {secClauses : List Clause} {wit : P4Witness F}
  (h_not_iso : ¬ (CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars)) :
  prob (P4Verify P secClauses wit) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) :=
  le_of_not_gt fun h_prob => h_not_iso (isolated_of_p4_prob_gt h_prob)

end P4

end Protocol

end LeanZKCEC
