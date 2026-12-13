import LeanZKCEC.Protocol.Ideal

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

section P3Baseline

variable {F : Type*} [Field F] [Fintype F]

structure P3BaselineHitWitness (F : Type*) [Semiring F] where
  lit : Literal
  qClause : Polynomial F
  qWitness : Polynomial F

structure P3BaselineWitness (F : Type*) [Semiring F] where
  W : LitSet
  uCons : Polynomial F
  vCons : Polynomial F
  hits : List (P3BaselineHitWitness F)

def P3BaselineConsDegOK (P : Params F) (wit : P3BaselineWitness F) : Prop :=
  wit.W ⊆ P.litDomain ∧
  wit.uCons.natDegree + wit.W.card ≤ P.degBound ∧
  wit.vCons.natDegree + (wit.W.image Literal.neg).card ≤ P.degBound

def P3BaselineConsEval (P : Params F) (wit : P3BaselineWitness F) (χ : F) : Prop :=
  BezoutEval (clausePoly P.enc wit.W) (clausePoly P.enc (wit.W.image Literal.neg))
    wit.uCons wit.vCons χ

def P3BaselineHitDegOK (P : Params F) (W : LitSet) (c : Clause)
    (h : P3BaselineHitWitness F) : Prop :=
  h.lit ∈ P.litDomain ∧
  c.card ≤ P.degBound ∧
  h.qClause.natDegree + 1 ≤ P.degBound ∧
  W.card ≤ P.degBound ∧
  h.qWitness.natDegree + 1 ≤ P.degBound

def P3BaselineHitEval (P : Params F) (W : LitSet) (c : Clause)
    (h : P3BaselineHitWitness F) (χ : F) : Prop :=
  (clausePoly P.enc c).eval χ = (litPoly P.enc h.lit).eval χ * h.qClause.eval χ ∧
  (clausePoly P.enc W).eval χ = (litPoly P.enc h.lit).eval χ * h.qWitness.eval χ

def P3BaselineDegOK (P : Params F) (secClauses : List Clause)
    (wit : P3BaselineWitness F) : Prop :=
  P3BaselineConsDegOK P wit ∧
  List.Forall₂ (P3BaselineHitDegOK P wit.W) secClauses wit.hits

def P3BaselineEval (P : Params F) (secClauses : List Clause)
    (wit : P3BaselineWitness F) (χ : F) : Prop :=
  P3BaselineConsEval P wit χ ∧
  List.Forall₂ (fun c h => P3BaselineHitEval P wit.W c h χ) secClauses wit.hits

def P3BaselineVerify (P : Params F) (secClauses : List Clause)
    (wit : P3BaselineWitness F) (χ : F) : Prop :=
  P3BaselineDegOK P secClauses wit ∧ P3BaselineEval P secClauses wit χ

private theorem card_varLits {V : VarSet} :
  (varLits V).card = 2 * V.card := by
  unfold varLits
  rw [Finset.card_biUnion]
  · have h_each : ∀ v ∈ V,
                    Finset.card (α := Literal) {⟨v, true⟩, ⟨v, false⟩} = 2 := by simp
    rw [Finset.sum_congr rfl h_each, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro l hl₁ hl₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl₁ hl₂
    rcases hl₁ with rfl | rfl <;>
    rcases hl₂ with h | h <;>
    cases h <;>
    exact hne rfl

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

private theorem forall₂_getElem {α β : Type*} {R : α → β → Prop}
  {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
  ∀ {i : ℕ}, (hx : i < xs.length) → (hy : i < ys.length) → R xs[i] ys[i] := by
  induction h with
  | nil =>
    intro i hx _
    simp at hx
  | cons hr _ ih =>
    intro i hx hy
    cases i with
    | zero => exact hr
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

omit [Fintype F] in
private theorem consistent_of_isCoprime_neg {enc : Literal → F} {W : LitSet}
  (h_cop : IsCoprime (clausePoly enc W) (clausePoly enc (W.image Literal.neg))) :
  W.Consistent := by
  intro l hl hneg
  obtain ⟨u, v, huv⟩ := h_cop
  have h_ev := congrArg (Polynomial.eval (enc l.neg)) huv
  have h_w0 : (clausePoly enc W).eval (enc l.neg) = 0 :=
    clausePoly_eval_mem hneg
  have h_neg0 : (clausePoly enc (W.image Literal.neg)).eval (enc l.neg) = 0 :=
    clausePoly_eval_mem (Finset.mem_image_of_mem Literal.neg hl)
  simp only [eval_add, eval_mul, eval_one, h_w0, h_neg0, mul_zero, add_zero] at h_ev
  exact zero_ne_one h_ev

private theorem prob_polyHitEval_of_not_valid
  {enc : Literal → F} {c : Clause} {l : Literal} {q : Polynomial F} {d : ℕ}
  (h_not : ¬ PolyHitWith enc c l q)
  (hd_c : c.card ≤ d) (hd_q : q.natDegree + 1 ≤ d) :
  prob (fun χ : F => (clausePoly enc c).eval χ = (litPoly enc l).eval χ * q.eval χ) ≤
    (d : ℚ) / (Fintype.card F : ℚ) := by
  have h_ne : clausePoly enc c ≠ litPoly enc l * q := h_not
  have h_deg_lhs : (clausePoly enc c).natDegree ≤ d := by
    rw [clausePoly_natDegree]
    exact hd_c
  have h_deg_rhs : (litPoly enc l * q).natDegree ≤ d := by
    have h1 := natDegree_mul_le (p := litPoly enc l) (q := q)
    rw [litPoly_natDegree] at h1
    omega
  have h_mono :
    prob (fun χ : F => (clausePoly enc c).eval χ = (litPoly enc l).eval χ * q.eval χ) ≤
    prob (fun χ : F => (clausePoly enc c).eval χ = (litPoly enc l * q).eval χ) := by
    apply prob_mono
    intro χ hχ
    simpa [eval_mul] using hχ
  exact h_mono.trans (prob_eval_eq_le_of_deg h_ne h_deg_lhs h_deg_rhs)

theorem exists_p3BaselineWitness_of_sat
  (P : Params F) (secClauses : List Clause)
  (h_vars_dom : varLits (CNF.vars secClauses.toFinset) ⊆ P.litDomain)
  (h_deg : 2 * (CNF.vars secClauses.toFinset).card ≤ P.degBound)
  (h_sat : CNF.Satisfiable secClauses.toFinset) :
  ∃ wit : P3BaselineWitness F, ∀ {χ : F}, P3BaselineVerify P secClauses wit χ := by
  set V : VarSet := CNF.vars secClauses.toFinset
  obtain ⟨ω, hω⟩ := h_sat
  let W : LitSet := trueLiterals ω V
  have hW_sub_varLits : W ⊆ varLits V := trueLiterals_subset_varLits
  have hW_dom : W ⊆ P.litDomain := hW_sub_varLits.trans h_vars_dom
  have hW_neg_dom : ∀ {l}, l ∈ W → l.neg ∈ P.litDomain := by
    intro l hl
    exact h_vars_dom (varLits_neg_mem (hW_sub_varLits hl))
  have hW_cons : W.Consistent := consistent_trueLiterals ω V
  have hW_cop : IsCoprime (clausePoly P.enc W) (clausePoly P.enc (W.image Literal.neg)) := by
    have h := isCoprime_neg_iff_consistent P.enc_injOn hW_dom hW_neg_dom
    simp [h, hW_cons]
  have h_bezout_le := exists_bezout_natDegree_le clausePoly_ne_zero hW_cop
  obtain ⟨uCons, vCons, h_cons_wit, hu_deg, hv_deg⟩ := h_bezout_le
  rw [clausePoly_natDegree] at hu_deg hv_deg
  have hW_card : W.card ≤ V.card := Finset.card_image_le
  have hWneg_card : (W.image Literal.neg).card ≤ W.card := Finset.card_image_le
  have h_each : ∀ {c}, c ∈ secClauses →
      ∃ h : P3BaselineHitWitness F,
        P3BaselineHitDegOK P W c h ∧
        ∀ {χ : F}, P3BaselineHitEval P W c h χ := by
    intro c hc
    have hc_fin : c ∈ secClauses.toFinset := List.mem_toFinset.mpr hc
    obtain ⟨l, hlc, hlW⟩ := hit_trueLiterals hω (Finset.Subset.refl V) hc_fin
    let qC : Polynomial F := clausePoly P.enc (c.erase l)
    let qW : Polynomial F := clausePoly P.enc (W.erase l)
    have h_hitC : PolyHitWith P.enc c l qC := polyHitWith_of_mem hlc
    have h_hitW : PolyHitWith P.enc W l qW := polyHitWith_of_mem hlW
    have hc_sub_varLits : c ⊆ varLits V :=
      clause_subset_varLits (CNF.clause_vars_subset hc_fin)
    have hc_card : c.card ≤ 2 * V.card := by
      have h1 := Finset.card_le_card hc_sub_varLits
      rw [card_varLits] at h1
      exact h1
    have hqC_deg : qC.natDegree + 1 = c.card := h_hitC.natDegree
    have hqW_deg : qW.natDegree + 1 = W.card := h_hitW.natDegree
    use ⟨l, qC, qW⟩
    constructor
    · dsimp [P3BaselineHitDegOK]
      use hW_dom hlW
      omega
    · intro χ
      exact ⟨h_hitC.eval χ, h_hitW.eval χ⟩
  obtain ⟨hits, h_hits⟩ := exists_forall₂_of_forall h_each
  use ⟨W, uCons, vCons, hits⟩
  intro χ
  constructor
  · constructor
    · dsimp [P3BaselineConsDegOK]
      constructor
      · exact hW_dom
      · omega
    · apply h_hits.imp
      intro c h hh
      exact hh.left
  · constructor
    · exact h_cons_wit.eval
    · apply h_hits.imp
      intro c h hh
      exact hh.right

theorem p3Baseline_complete
  {P : Params F} {secClauses : List Clause}
  (h_vars_dom : varLits (CNF.vars secClauses.toFinset) ⊆ P.litDomain)
  (h_deg : 2 * (CNF.vars secClauses.toFinset).card ≤ P.degBound)
  (h_sat : CNF.Satisfiable secClauses.toFinset) :
  ∃ wit : P3BaselineWitness F, prob (P3BaselineVerify P secClauses wit) = 1 := by
  obtain ⟨wit, hwit⟩ := exists_p3BaselineWitness_of_sat P secClauses h_vars_dom h_deg h_sat
  use wit
  apply prob_of_forall
  intro χ
  exact hwit

theorem p3Baseline_sound
  {P : Params F} {secClauses : List Clause} {wit : P3BaselineWitness F}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_unsat : ¬ CNF.Satisfiable secClauses.toFinset) :
  prob (P3BaselineVerify P secClauses wit) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  by_cases h_deg : P3BaselineDegOK P secClauses wit
  · obtain ⟨h_cons_deg, h_hits_deg⟩ := h_deg
    by_cases h_cons : wit.W.Consistent
    · have h_not_all_hit : ¬ ∀ c ∈ secClauses.toFinset, ∃ l, l ∈ c ∧ l ∈ wit.W := by
        intro h_all
        exact h_unsat (CNF.satisfiable_of_hitting h_cons (fun hc => h_all _ hc))
      push Not at h_not_all_hit
      obtain ⟨c, hc_fin, h_no_hit⟩ := h_not_all_hit
      have hc_mem : c ∈ secClauses := List.mem_toFinset.mp hc_fin
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc_mem
      have h_len : secClauses.length = wit.hits.length := h_hits_deg.length_eq
      have hi_h : i < wit.hits.length := by
        rw [h_len] at hi
        exact hi
      let h : P3BaselineHitWitness F := wit.hits[i]
      have h_hit_deg_i : P3BaselineHitDegOK P wit.W secClauses[i] h :=
        forall₂_getElem h_hits_deg hi hi_h
      obtain ⟨hl_dom, hc_deg, hqC_deg, hW_deg, hqW_deg⟩ := h_hit_deg_i
      by_cases h_hitC : PolyHitWith P.enc secClauses[i] h.lit h.qClause
      · have h_l_in_c : h.lit ∈ secClauses[i] :=
          mem_of_clausePoly_eval_eq_zero P.enc_injOn (h_dom hc_mem) hl_dom h_hitC.eval_eq_zero
        have h_not_hitW : ¬ PolyHitWith P.enc wit.W h.lit h.qWitness := by
          intro h_hitW
          have h_l_in_W : h.lit ∈ wit.W :=
            mem_of_clausePoly_eval_eq_zero P.enc_injOn h_cons_deg.left hl_dom h_hitW.eval_eq_zero
          exact h_no_hit h.lit h_l_in_c h_l_in_W
        have h_mono :
          prob (P3BaselineVerify P secClauses wit) ≤
          prob (fun χ : F =>
            (clausePoly P.enc wit.W).eval χ =
              (litPoly P.enc h.lit).eval χ * h.qWitness.eval χ) := by
          apply prob_mono
          intro χ hχ
          exact (forall₂_getElem hχ.right.right hi hi_h).right
        exact h_mono.trans (prob_polyHitEval_of_not_valid h_not_hitW hW_deg hqW_deg)
      · have h_mono :
          prob (P3BaselineVerify P secClauses wit) ≤
          prob (fun χ : F =>
            (clausePoly P.enc secClauses[i]).eval χ =
              (litPoly P.enc h.lit).eval χ * h.qClause.eval χ) := by
          apply prob_mono
          intro χ hχ
          exact (forall₂_getElem hχ.right.right hi hi_h).left
        exact h_mono.trans (prob_polyHitEval_of_not_valid h_hitC hc_deg hqC_deg)
    · have h_not_cop :
        ¬ IsCoprime (clausePoly P.enc wit.W) (clausePoly P.enc (wit.W.image Literal.neg)) := by
        intro h_cop
        exact h_cons (consistent_of_isCoprime_neg h_cop)
      have h_du : wit.uCons.natDegree + (clausePoly P.enc wit.W).natDegree ≤ P.degBound := by
        rw [clausePoly_natDegree]
        exact h_cons_deg.right.left
      have h_dv :
        wit.vCons.natDegree + (clausePoly P.enc (wit.W.image Literal.neg)).natDegree ≤
          P.degBound := by
        rw [clausePoly_natDegree]
        exact h_cons_deg.right.right
      have h_mono :
        prob (P3BaselineVerify P secClauses wit) ≤
        prob (fun χ : F =>
          BezoutEval (clausePoly P.enc wit.W)
            (clausePoly P.enc (wit.W.image Literal.neg)) wit.uCons wit.vCons χ) := by
        apply prob_mono
        intro χ hχ
        exact hχ.right.left
      exact h_mono.trans (prob_bezoutEval_of_not_coprime h_not_cop h_du h_dv)
  · apply prob_le_div_of_false
    intro χ hχ
    exact h_deg hχ.left

theorem satisfiable_of_p3Baseline_prob_gt
  {P : Params F} {secClauses : List Clause} {wit : P3BaselineWitness F}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (P3BaselineVerify P secClauses wit)) :
  CNF.Satisfiable secClauses.toFinset := by
  by_contra h_unsat
  exact not_lt_of_ge (p3Baseline_sound h_dom h_unsat) h_prob

end P3Baseline

end Protocol

end LeanZKCEC
