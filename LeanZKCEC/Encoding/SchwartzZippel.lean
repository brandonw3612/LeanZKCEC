import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card

import LeanZKCEC.Encoding.Resolution

namespace LeanZKCEC

namespace Encoding

open Polynomial
open scoped Classical

section RootCounting

variable {F : Type*} [Field F]

theorem card_roots_in_le_natDegree {P : Polynomial F} (hP : P ≠ 0) {T : Finset F} :
  (T.filter fun χ => P.eval χ = 0).card ≤ P.natDegree := by
  have hsub : T.filter (fun χ => P.eval χ = 0) ⊆ P.roots.toFinset := by
    intro χ hχ
    rw [Finset.mem_filter] at hχ
    obtain ⟨_, hχ⟩ := hχ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP, IsRoot]
    exact hχ
  apply (Finset.card_le_card hsub).trans
  apply (Multiset.toFinset_card_le _).trans
  exact P.card_roots'

theorem card_eval_eq_le_max_natDegree {P Q : Polynomial F} {T : Finset F}
  (hne : P ≠ Q) :
  (T.filter fun χ => P.eval χ = Q.eval χ).card ≤ max P.natDegree Q.natDegree := by
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have h_eq :
    (T.filter fun χ => P.eval χ = Q.eval χ) =
    (T.filter fun χ => (P - Q).eval χ = 0) := by
    ext χ
    simp [eval_sub, sub_eq_zero]
  rw [h_eq]
  apply (card_roots_in_le_natDegree hsub_ne).trans
  exact natDegree_sub_le P Q

theorem card_eval_eq_le_of_deg {P Q : Polynomial F} {d : ℕ} {T : Finset F}
  (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
  (T.filter fun χ => P.eval χ = Q.eval χ).card ≤ d := by
  apply (card_eval_eq_le_max_natDegree hne).trans
  exact max_le hP hQ

end RootCounting

section UniformProb

variable {F : Type*} [Fintype F]

noncomputable def badCount (p : F → Prop) : ℕ :=
  (Finset.univ.filter p).card

noncomputable def prob (p : F → Prop) : ℚ :=
  (badCount p : ℚ) / (Fintype.card F : ℚ)

theorem badCount_eq_card_filter {p : F → Prop} [DecidablePred p] :
  badCount p = (Finset.univ.filter p).card := by
  unfold badCount
  congr 1
  ext x
  simp

theorem badCount_le_card {p : F → Prop} :
  badCount p ≤ Fintype.card F := by
  unfold badCount
  exact Finset.card_filter_le Finset.univ p

theorem badCount_mono {p q : F → Prop}
  (h : ∀ x, p x → q x) :
  badCount p ≤ badCount q := by
  unfold badCount
  apply Finset.card_le_card
  intro x hx
  rw [Finset.mem_filter] at *
  obtain ⟨hx, hpx⟩ := hx
  exact ⟨hx, h x hpx⟩

theorem badCount_or_le {p q : F → Prop} :
  badCount (fun x => p x ∨ q x) ≤ badCount p + badCount q := by
  unfold badCount
  have hsub :
    Finset.univ.filter (fun x => p x ∨ q x) ⊆
    Finset.univ.filter p ∪ Finset.univ.filter q := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨hx, hpq⟩ := hx
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hpq with hp | hq <;> simp_all
  convert (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem badCount_exists_le {ι : Type*} {I : Finset ι} {p : ι → F → Prop} :
  badCount (fun x => ∃ i ∈ I, p i x) ≤ ∑ i ∈ I, badCount (p i) := by
  unfold badCount
  have hsub :
    Finset.univ.filter (fun x => ∃ i ∈ I, p i x) ⊆
    I.biUnion (fun i => Finset.univ.filter (p i)) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨_, i, hi, hpx⟩ := hx
    rw [Finset.mem_biUnion]
    exact ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpx⟩⟩
  convert (Finset.card_le_card hsub).trans Finset.card_biUnion_le

theorem prob_nonneg {p : F → Prop} :
  0 ≤ prob p := by
  unfold prob
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem prob_le_one {p : F → Prop} :
  prob p ≤ 1 := by
  unfold prob
  by_cases h0 : Fintype.card F = 0
  · simp [h0]
  · have hpos : (0 : ℚ) < (Fintype.card F : ℚ) := by
      rw [Nat.cast_pos]
      exact Nat.pos_of_ne_zero h0
    rw [div_le_one hpos, Nat.cast_le]
    exact badCount_le_card

theorem prob_mono {p q : F → Prop}
  (h : ∀ x, p x → q x) :
  prob p ≤ prob q := by
  unfold prob
  gcongr
  exact badCount_mono h

theorem prob_le_of_badCount_le {p : F → Prop} {k : ℕ}
  (h : badCount p ≤ k) :
  prob p ≤ (k : ℚ) / (Fintype.card F : ℚ) := by
  unfold prob
  gcongr

theorem prob_or_le {p q : F → Prop} :
  prob (fun x => p x ∨ q x) ≤ prob p + prob q := by
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  gcongr
  exact badCount_or_le

theorem prob_exists_le {ι : Type*} {I : Finset ι} {p : ι → F → Prop} :
  prob (fun x => ∃ i ∈ I, p i x) ≤ ∑ i ∈ I, prob (p i) := by
  unfold prob
  rw [← Finset.sum_div, ← Nat.cast_sum]
  gcongr
  exact badCount_exists_le

end UniformProb

section SchwartzZippel

variable {F : Type*} [Field F] [Fintype F]

theorem prob_eval_eq_zero_le {P : Polynomial F} (hP : P ≠ 0) :
  prob (fun χ : F => P.eval χ = 0) ≤ (P.natDegree : ℚ) / (Fintype.card F : ℚ) := by
  apply prob_le_of_badCount_le
  rw [badCount_eq_card_filter]
  exact card_roots_in_le_natDegree hP

theorem prob_eval_eq_le {P Q : Polynomial F} (hne : P ≠ Q) :
  prob (fun χ : F => P.eval χ = Q.eval χ) ≤
    ((max P.natDegree Q.natDegree : ℕ) : ℚ) / (Fintype.card F : ℚ) := by
  apply prob_le_of_badCount_le
  rw [badCount_eq_card_filter]
  exact card_eval_eq_le_max_natDegree hne

theorem prob_eval_eq_le_of_deg {P Q : Polynomial F} {d : ℕ}
  (hne : P ≠ Q) (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) :
  prob (fun χ : F => P.eval χ = Q.eval χ) ≤ (d : ℚ) / (Fintype.card F : ℚ) := by
  apply prob_le_of_badCount_le
  rw [badCount_eq_card_filter]
  exact card_eval_eq_le_of_deg hne hP hQ

theorem prob_forall_eval_eq_le {eqs : List (Polynomial F × Polynomial F)} {d : ℕ}
  (h_not_all : ¬ ∀ e ∈ eqs, e.1 = e.2)
  (h_deg : ∀ e ∈ eqs, e.1.natDegree ≤ d ∧ e.2.natDegree ≤ d) :
  prob (fun χ : F => ∀ e ∈ eqs, e.1.eval χ = e.2.eval χ) ≤
    (d : ℚ) / (Fintype.card F : ℚ) := by
  push Not at h_not_all
  obtain ⟨e₀, he₀, hne⟩ := h_not_all
  have hmono :
    prob (fun χ : F => ∀ e ∈ eqs, e.1.eval χ = e.2.eval χ) ≤
    prob (fun χ : F => e₀.1.eval χ = e₀.2.eval χ) := by
    apply prob_mono
    intro χ hall
    exact hall e₀ he₀
  have ⟨hd1, hd2⟩ := h_deg e₀ he₀
  exact hmono.trans (prob_eval_eq_le_of_deg hne hd1 hd2)

theorem prob_polyResStepEval_of_not_valid
  {enc : Literal → F}
  {c c' r : Clause} {p : Literal} {q q' : Polynomial F} {d : ℕ}
  (h_not : ¬ PolyResStepWith enc c c' r p q q')
  (hd_l : c.card + q.natDegree ≤ d)
  (hd_r : c'.card + q'.natDegree ≤ d)
  (hd_res : r.card + 1 ≤ d) :
  prob (fun χ : F => PolyResStepEval enc c c' r p q q' χ) ≤
    (d : ℚ) / (Fintype.card F : ℚ) := by
  unfold PolyResStepWith at h_not
  have h_deg_rhs_l : (litPoly enc p * clausePoly enc r).natDegree ≤ d := by
    have h1 := natDegree_mul_le (p := litPoly enc p) (q := clausePoly enc r)
    rw [litPoly_natDegree, clausePoly_natDegree] at h1
    omega
  have h_deg_rhs_r : (litPoly enc p.neg * clausePoly enc r).natDegree ≤ d := by
    have h1 := natDegree_mul_le (p := litPoly enc p.neg) (q := clausePoly enc r)
    rw [litPoly_natDegree, clausePoly_natDegree] at h1
    omega
  by_cases hl : clausePoly enc c * q = litPoly enc p * clausePoly enc r
  · have hr : clausePoly enc c' * q' ≠ litPoly enc p.neg * clausePoly enc r := by
      intro hr'
      exact h_not ⟨hl, hr'⟩
    have h_deg_lhs_r : (clausePoly enc c' * q').natDegree ≤ d := by
      have h1 := natDegree_mul_le (p := clausePoly enc c') (q := q')
      rw [clausePoly_natDegree] at h1
      omega
    have hmono :
      prob (fun χ : F => PolyResStepEval enc c c' r p q q' χ) ≤
      prob (fun χ : F => (clausePoly enc c' * q').eval χ =
                         (litPoly enc p.neg * clausePoly enc r).eval χ) := by
      apply prob_mono
      intro χ hχ
      simpa [eval_mul] using hχ.2
    exact hmono.trans (prob_eval_eq_le_of_deg hr h_deg_lhs_r h_deg_rhs_r)
  · have h_deg_lhs_l : (clausePoly enc c * q).natDegree ≤ d := by
      have h1 := natDegree_mul_le (p := clausePoly enc c) (q := q)
      rw [clausePoly_natDegree] at h1
      omega
    have hmono :
      prob (fun χ : F => PolyResStepEval enc c c' r p q q' χ) ≤
      prob (fun χ : F => (clausePoly enc c * q).eval χ =
                         (litPoly enc p * clausePoly enc r).eval χ) := by
      apply prob_mono
      intro χ hχ
      simpa [eval_mul] using hχ.1
    exact hmono.trans (prob_eval_eq_le_of_deg hl h_deg_lhs_l h_deg_rhs_l)

end SchwartzZippel

end Encoding

end LeanZKCEC
