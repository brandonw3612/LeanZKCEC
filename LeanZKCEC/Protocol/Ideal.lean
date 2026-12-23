import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision

import LeanZKCEC.Logic.Miter
import LeanZKCEC.Encoding.Checks
import LeanZKCEC.Encoding.SchwartzZippel

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

structure Params (F : Type*) [Field F] [Fintype F] where
  I : Miter.Interface
  pubClauses : List Clause
  pubClauses_eq : pubClauses.toFinset = I.Φpub
  enc : Literal → F
  litDomain : LitSet
  enc_injOn : Set.InjOn enc (litDomain : Set Literal)
  pub_in_domain : ∀ c ∈ pubClauses, c ⊆ litDomain
  forbid_in_domain : varLits (I.Φpub.vars \ I.ioVars) ⊆ litDomain
  degBound : ℕ

namespace Params

variable {F : Type*} [Field F] [Fintype F]

theorem pub_in_domain_finset {P : Params F} {c : Clause}
  (hc : c ∈ P.I.Φpub) :
  c ⊆ P.litDomain := by
  rw [← P.pubClauses_eq, List.mem_toFinset] at hc
  exact P.pub_in_domain c hc

/-- A concrete instance over `ZMod p`. For completeness, `V` must also cover the wires of the
implementation and the variables of the refutation. -/
noncomputable def ofVars (I : Miter.Interface) (V : VarSet) (d p : ℕ) [Fact p.Prime]
  (h_pub : I.Φpub.vars ⊆ V) (hp : ∀ v ∈ V, 2 * v + 1 < p) : Params (ZMod p) where
  I := I
  pubClauses := I.Φpub.toList
  pubClauses_eq := by simp
  enc := natCastEnc (ZMod p)
  litDomain := varLits V
  enc_injOn := by
    apply natCastEnc_injOn
    right
    intro l hl
    rw [ZMod.ringChar_zmod_n]
    have h_lt : (2 * l.var + 1 : ℕ) < p := hp l.var (mem_varLits.mp hl)
    unfold litToNat
    split <;> omega
  pub_in_domain := fun c hc => cnf_clause_subset_varLits h_pub c (Finset.mem_toList.mp hc)
  forbid_in_domain := varLits_mono (Finset.sdiff_subset.trans h_pub)
  degBound := d

end Params

theorem exists_forall₂_of_forall {α β : Type*} {R : α → β → Prop} :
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

section ProbHelpers

variable {F : Type*} [Fintype F]

theorem prob_of_forall [Nonempty F] {p : F → Prop} (h : ∀ χ : F, p χ) :
  prob p = 1 := by
  unfold prob
  rw [badCount_eq_card_filter]
  have hfilt : (Finset.univ.filter p) = Finset.univ := by
    ext χ
    simp [h χ]
  rw [hfilt, Finset.card_univ]
  have hpos : (Fintype.card F : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact div_self hpos

theorem prob_of_not_exists {p : F → Prop} (h : ∀ χ : F, ¬ p χ) :
  prob p = 0 := by
  unfold prob
  rw [badCount_eq_card_filter]
  have hfilt : (Finset.univ.filter p) = ∅ := by
    ext χ
    simp [h χ]
  rw [hfilt, Finset.card_empty]
  simp

theorem prob_le_div_of_false {p : F → Prop} {d : ℕ} (h : ∀ χ : F, ¬ p χ) :
  prob p ≤ (d : ℚ) / (Fintype.card F : ℚ) := by
  rw [prob_of_not_exists h]
  exact div_nonneg (Nat.cast_nonneg d) (Nat.cast_nonneg _)

theorem prob_and_le_left {p q : F → Prop} :
  prob (fun χ => p χ ∧ q χ) ≤ prob p := by
  apply prob_mono
  intro x ⟨hp, hq⟩
  exact hp

theorem prob_and_le_right {p q : F → Prop} :
  prob (fun χ => p χ ∧ q χ) ≤ prob q := by
  apply prob_mono
  intro x ⟨hp, hq⟩
  exact hq

end ProbHelpers

section BezoutCheck

variable {F : Type*} [Field F]

def BezoutWitness (P Q u v : Polynomial F) : Prop :=
  u * P + v * Q = 1

def BezoutEval (P Q u v : Polynomial F) (χ : F) : Prop :=
  u.eval χ * P.eval χ + v.eval χ * Q.eval χ = 1

theorem BezoutWitness.eval {P Q u v : Polynomial F} {χ : F}
  (h : BezoutWitness P Q u v) :
  BezoutEval P Q u v χ := by
  have h_ev := congrArg (Polynomial.eval χ) h
  simpa [BezoutEval, eval_add, eval_mul, eval_one] using h_ev

theorem BezoutWitness.isCoprime {P Q u v : Polynomial F}
  (h : BezoutWitness P Q u v) :
  IsCoprime P Q :=
  ⟨u, v, h⟩

theorem prob_bezoutEval_of_not_coprime [Fintype F]
  {P Q u v : Polynomial F} {d : ℕ}
  (h_not : ¬ IsCoprime P Q)
  (hd_u : u.natDegree + P.natDegree ≤ d)
  (hd_v : v.natDegree + Q.natDegree ≤ d) :
  prob (fun χ : F => BezoutEval P Q u v χ) ≤ (d : ℚ) / (Fintype.card F : ℚ) := by
  have hne : u * P + v * Q ≠ 1 := by
    intro h1
    exact h_not ⟨u, v, h1⟩
  have hd_lhs : (u * P + v * Q).natDegree ≤ d := by
    have h1 := natDegree_add_le (u * P) (v * Q)
    have h2 := natDegree_mul_le (p := u) (q := P)
    have h3 := natDegree_mul_le (p := v) (q := Q)
    omega
  let one : Polynomial F := 1
  have hd_rhs : one.natDegree ≤ d := by
    simp [one]
  have hmono :
    prob (fun χ : F => BezoutEval P Q u v χ) ≤
    prob (fun χ : F => (u * P + v * Q).eval χ = one.eval χ) := by
    apply prob_mono
    intro χ hχ
    simpa [one, BezoutEval, eval_add, eval_mul, eval_one] using hχ
  exact hmono.trans (prob_eval_eq_le_of_deg hne hd_lhs hd_rhs)

theorem exists_bezout_natDegree_le {P Q : Polynomial F}
  (hQ : Q ≠ 0) (hcop : IsCoprime P Q) :
  ∃ u v : Polynomial F,
    BezoutWitness P Q u v ∧
    u.natDegree ≤ Q.natDegree ∧
    v.natDegree ≤ P.natDegree := by
  by_cases hQ0 : Q.natDegree = 0
  · set c : F := Q.coeff 0
    have hQ_eq : Q = C c := eq_C_of_natDegree_eq_zero hQ0
    have hc_ne : c ≠ 0 := by
      intro hc
      apply hQ
      rw [hQ_eq, hc, map_zero]
    refine ⟨0, C c⁻¹, ?_, by simp, by simp⟩
    unfold BezoutWitness
    rw [zero_mul, zero_add, hQ_eq, ← map_mul, inv_mul_cancel₀ hc_ne, map_one]
  · have hQ_pos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0
    obtain ⟨u, v, huv⟩ := hcop
    let u' : Polynomial F := u % Q
    let k : Polynomial F := u / Q
    let v' : Polynomial F := v + k * P
    have h_div : Q * k + u' = u := EuclideanDomain.div_add_mod u Q
    have h_wit : BezoutWitness P Q u' v' := by
      unfold BezoutWitness
      calc
        u' * P + v' * Q = (Q * k + u') * P + v * Q := by
          dsimp [v']
          ring
        _ = u * P + v * Q := by rw [h_div]
        _ = 1 := huv
    have hu'_lt : u'.natDegree < Q.natDegree := by
      have hdeg_lt : u'.degree < Q.degree := Polynomial.degree_mod_lt u hQ
      rw [degree_eq_natDegree hQ] at hdeg_lt
      by_cases hu'0 : u' = 0
      · rw [hu'0, natDegree_zero]
        exact hQ_pos
      · rw [natDegree_lt_iff_degree_lt hu'0]
        exact hdeg_lt
    have hv'_le : v'.natDegree ≤ P.natDegree := by
      by_cases hv'0 : v' = 0
      · rw [hv'0, natDegree_zero]
        exact Nat.zero_le _
      · have h_vQ : v' * Q = 1 - u' * P := eq_sub_of_add_eq' h_wit
        have h_lhs_deg : (v' * Q).natDegree = v'.natDegree + Q.natDegree :=
          natDegree_mul hv'0 hQ
        have h_rhs_deg : (1 - u' * P).natDegree ≤ u'.natDegree + P.natDegree := by
          have h1 := natDegree_sub_le (1 : Polynomial F) (u' * P)
          have h2 := natDegree_mul_le (p := u') (q := P)
          simp only [natDegree_one] at h1
          omega
        rw [h_vQ] at h_lhs_deg
        omega
    use u', v'
    constructor
    · exact h_wit
    · constructor
      · exact Nat.le_of_lt hu'_lt
      · exact hv'_le

end BezoutCheck

/-!
Soundness is proved by extraction: if a check that implies `P(χ) = Q(χ)` accepts with
probability above `d / |F|`, then `P = Q` already holds as polynomials.
-/

section Extraction

theorem exists_of_prob_gt {F : Type*} [Fintype F] {p : F → Prop} {d : ℕ}
  (h_prob : (d : ℚ) / (Fintype.card F : ℚ) < prob p) :
  ∃ χ, p χ := by
  by_contra h_none
  push Not at h_none
  exact not_lt_of_ge (prob_le_div_of_false h_none) h_prob

theorem prob_gt_mono {F : Type*} [Fintype F] {p q : F → Prop} {ε : ℚ}
  (h_prob : ε < prob p) (h_imp : ∀ χ, p χ → q χ) :
  ε < prob q :=
  h_prob.trans_le (prob_mono h_imp)

variable {F : Type*} [Field F] [Fintype F] {p : F → Prop} {d : ℕ}

theorem eq_of_prob_gt {P Q : Polynomial F}
  (h_prob : (d : ℚ) / (Fintype.card F : ℚ) < prob p)
  (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
  (h_imp : ∀ χ, p χ → P.eval χ = Q.eval χ) :
  P = Q := by
  by_contra h_ne
  exact not_lt_of_ge (prob_eval_eq_le_of_deg h_ne hP hQ) (prob_gt_mono h_prob h_imp)

theorem isCoprime_of_prob_gt {P Q u v : Polynomial F}
  (h_prob : (d : ℚ) / (Fintype.card F : ℚ) < prob p)
  (hd_u : u.natDegree + P.natDegree ≤ d) (hd_v : v.natDegree + Q.natDegree ≤ d)
  (h_imp : ∀ χ, p χ → BezoutEval P Q u v χ) :
  IsCoprime P Q := by
  by_contra h_not
  exact not_lt_of_ge (prob_bezoutEval_of_not_coprime h_not hd_u hd_v)
    (prob_gt_mono h_prob h_imp)

theorem polyHitWith_of_prob_gt {enc : Literal → F} {c : Clause} {l : Literal} {q : Polynomial F}
  (h_prob : (d : ℚ) / (Fintype.card F : ℚ) < prob p)
  (hd_c : c.card ≤ d) (hd_q : q.natDegree + 1 ≤ d)
  (h_imp : ∀ χ, p χ → (clausePoly enc c).eval χ = (litPoly enc l).eval χ * q.eval χ) :
  PolyHitWith enc c l q := by
  apply eq_of_prob_gt h_prob
  · rw [clausePoly_natDegree]
    exact hd_c
  · have h_deg := natDegree_mul_le (p := litPoly enc l) (q := q)
    rw [litPoly_natDegree] at h_deg
    omega
  · simpa [eval_mul] using h_imp

end Extraction

end Protocol

end LeanZKCEC
