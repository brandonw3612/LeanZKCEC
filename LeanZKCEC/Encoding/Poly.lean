import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Coprime.Basic

import LeanZKCEC.Logic.Vars

namespace LeanZKCEC

namespace Encoding

open Polynomial

def litToNat (l : Literal) : ℕ :=
  2 * l.var + if l.pos then 0 else 1

theorem litToNat_injective : Function.Injective litToNat := by
  intro ⟨v₁, p₁⟩ ⟨v₂, p₂⟩ h
  simp only [litToNat] at h
  cases p₁ <;> cases p₂ <;> simp at h ⊢ <;> omega

def natCastEnc (F : Type*) [Semiring F] (l : Literal) : F :=
  (litToNat l : F)

theorem natCastEnc_injOn {F : Type*} [Field F] {S : LitSet}
  (h_char : ringChar F = 0 ∨ ∀ l ∈ S, litToNat l < ringChar F) :
  Set.InjOn (natCastEnc F) S := by
  intro l₁ hl₁ l₂ hl₂ heq
  apply litToNat_injective
  rcases h_char with h0 | hlt
  · have h_cp : CharP F 0 := by
      rw [← h0]
      exact ringChar.charP F
    have h_cz : CharZero F := CharP.charP_to_charZero F
    exact Nat.cast_injective heq
  · have h1 := hlt l₁ hl₁
    have h2 := hlt l₂ hl₂
    have hspec := ringChar.spec F
    have h_eq : (litToNat l₁ : F) = (litToNat l₂ : F) := heq
    rcases le_total (litToNat l₁) (litToNat l₂) with hle | hle
    · have hsub : ((litToNat l₂ - litToNat l₁ : ℕ) : F) = 0 := by
        rw [Nat.cast_sub hle, h_eq, sub_self]
      have hdvd : ringChar F ∣ litToNat l₂ - litToNat l₁ := (hspec _).mp hsub
      have hzero : litToNat l₂ - litToNat l₁ = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hsub : ((litToNat l₁ - litToNat l₂ : ℕ) : F) = 0 := by
        rw [Nat.cast_sub hle, h_eq, sub_self]
      have hdvd : ringChar F ∣ litToNat l₁ - litToNat l₂ := (hspec _).mp hsub
      have hzero : litToNat l₁ - litToNat l₂ = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega

section PolynomialEncoding

variable {F : Type*} [Field F] {enc : Literal → F}

noncomputable def litPoly (enc : Literal → F) (l : Literal) : Polynomial F :=
  X - C (enc l)

noncomputable def clausePoly (enc : Literal → F) (c : Clause) : Polynomial F :=
  ∏ l ∈ c, litPoly enc l

theorem litPoly_monic {l : Literal} : (litPoly enc l).Monic :=
  monic_X_sub_C (enc l)

theorem litPoly_ne_zero {l : Literal} : litPoly enc l ≠ 0 :=
  litPoly_monic.ne_zero

@[simp]
theorem litPoly_natDegree (l : Literal) : (litPoly enc l).natDegree = 1 :=
  natDegree_X_sub_C (enc l)

@[simp]
theorem litPoly_eval {l : Literal} {x : F} :
  (litPoly enc l).eval x = x - enc l := by
  simp [litPoly]

theorem litPoly_eval_eq_zero {l : Literal} {x : F} :
  (litPoly enc l).eval x = 0 ↔ x = enc l := by
  simp [sub_eq_zero]

theorem litPoly_isRoot {l : Literal} {x : F} :
  (litPoly enc l).IsRoot x ↔ x = enc l :=
  litPoly_eval_eq_zero

theorem litPoly_dvd_iff_eval_eq_zero {l : Literal} {P : Polynomial F} :
  litPoly enc l ∣ P ↔ P.eval (enc l) = 0 := by
  rw [litPoly, dvd_iff_isRoot, IsRoot]

theorem litPoly_isCoprime_of_ne {l₁ l₂ : Literal}
  (h : enc l₁ ≠ enc l₂) :
  IsCoprime (litPoly enc l₁) (litPoly enc l₂) := by
  have hsub : enc l₂ - enc l₁ ≠ 0 := sub_ne_zero.mpr h.symm
  refine ⟨C (enc l₂ - enc l₁)⁻¹, -C (enc l₂ - enc l₁)⁻¹, ?_⟩
  simp only [litPoly]
  calc
    C (enc l₂ - enc l₁)⁻¹ * (X - C (enc l₁)) +
        -C (enc l₂ - enc l₁)⁻¹ * (X - C (enc l₂))
      = C (enc l₂ - enc l₁)⁻¹ * C (enc l₂ - enc l₁) := by
          rw [map_sub]; ring
    _ = C ((enc l₂ - enc l₁)⁻¹ * (enc l₂ - enc l₁)) := by
          rw [← map_mul]
    _ = 1 := by
          rw [inv_mul_cancel₀ hsub, map_one]

@[simp]
theorem clausePoly_empty : clausePoly enc ∅ = 1 := by
  simp [clausePoly]

@[simp]
theorem clausePoly_singleton {l : Literal} :
  clausePoly enc {l} = litPoly enc l := by
  simp [clausePoly]

theorem clausePoly_insert {l : Literal} {c : Clause}
  (h : l ∉ c) :
  clausePoly enc (insert l c) = litPoly enc l * clausePoly enc c := by
  simp [clausePoly, Finset.prod_insert h]

theorem clausePoly_erase {l : Literal} {c : Clause}
  (h : l ∈ c) :
  litPoly enc l * clausePoly enc (c.erase l) = clausePoly enc c := by
  simp [clausePoly, Finset.mul_prod_erase _ _ h]

theorem clausePoly_union_of_disjoint {c₁ c₂ : Clause}
  (h : Disjoint c₁ c₂) :
  clausePoly enc (c₁ ∪ c₂) = clausePoly enc c₁ * clausePoly enc c₂ := by
  simp [clausePoly, Finset.prod_union h]

theorem clausePoly_mul_sdiff {c₁ c₂ : Clause}
  (h : c₁ ⊆ c₂) :
  clausePoly enc c₁ * clausePoly enc (c₂ \ c₁) = clausePoly enc c₂ := by
  rw [← clausePoly_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset h]

theorem clausePoly_monic {c : Clause} : (clausePoly enc c).Monic := by
  apply monic_prod_of_monic
  intros
  exact litPoly_monic

theorem clausePoly_ne_zero {c : Clause} : clausePoly enc c ≠ 0 :=
  clausePoly_monic.ne_zero

@[simp]
theorem clausePoly_natDegree {c : Clause} :
  (clausePoly enc c).natDegree = c.card := by
  unfold clausePoly
  have h_monic : ∀ l ∈ c, (litPoly enc l).Monic := by
    intros
    exact litPoly_monic
  rw [natDegree_prod_of_monic _ _ h_monic]
  simp [litPoly_natDegree]

theorem clausePoly_eq_one_iff {c : Clause} :
  clausePoly enc c = 1 ↔ c = ∅ := by
  constructor
  · intro h
    rw [← Finset.card_eq_zero,
        ← clausePoly_natDegree (F := F),
        h,
        natDegree_one]
  · rintro rfl
    exact clausePoly_empty

@[simp]
theorem clausePoly_eval {c : Clause} {x : F} :
  (clausePoly enc c).eval x = ∏ l ∈ c, (x - enc l) := by
  unfold clausePoly
  rw [eval_prod]
  simp [litPoly_eval]

theorem clausePoly_eval_eq_zero {c : Clause} {x : F} :
  (clausePoly enc c).eval x = 0 ↔ ∃ l ∈ c, enc l = x := by
  rw [clausePoly_eval, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

theorem clausePoly_eval_mem {c : Clause} {l : Literal}
  (hl : l ∈ c) :
  (clausePoly enc c).eval (enc l) = 0 := by
  rw [clausePoly_eval_eq_zero]
  exact ⟨l, hl, rfl⟩

theorem litPoly_dvd_clausePoly {c : Clause} {l : Literal}
  (hl : l ∈ c) :
  litPoly enc l ∣ clausePoly enc c := by
  rw [litPoly_dvd_iff_eval_eq_zero]
  exact clausePoly_eval_mem hl

theorem clausePoly_dvd_of_subset {c₁ c₂ : Clause}
  (h : c₁ ⊆ c₂) :
  clausePoly enc c₁ ∣ clausePoly enc c₂ := by
  use clausePoly enc (c₂ \ c₁)
  symm
  exact clausePoly_mul_sdiff h

theorem clausePoly_insert_dvd {p : Literal} {r : Clause} :
  clausePoly enc (insert p r) ∣ litPoly enc p * clausePoly enc r := by
  by_cases hp : p ∈ r
  · rw [Finset.insert_eq_of_mem hp]
    exact dvd_mul_left (clausePoly enc r) (litPoly enc p)
  · rw [clausePoly_insert hp]

theorem clausePoly_dvd_mul_litPoly_of_subset {c r : Clause} {p : Literal}
  (h : c ⊆ insert p r) :
  clausePoly enc c ∣ litPoly enc p * clausePoly enc r := by
  apply (clausePoly_dvd_of_subset h).trans
  exact clausePoly_insert_dvd

theorem clausePoly_roots {c : Clause} :
  (clausePoly enc c).roots = c.val.map enc := by
  unfold clausePoly
  let lp := fun l => litPoly enc l
  rw [roots_prod lp c clausePoly_ne_zero]
  subst lp
  simp [litPoly, roots_X_sub_C]

theorem mem_of_clausePoly_eval_eq_zero {S : LitSet} {c : Clause} {l : Literal}
  (h_inj : Set.InjOn enc (S : Set Literal)) (hc : c ⊆ S) (hl : l ∈ S)
  (h0 : (clausePoly enc c).eval (enc l) = 0) :
  l ∈ c := by
  rw [clausePoly_eval_eq_zero] at h0
  obtain ⟨l', hl', heq⟩ := h0
  have h_eq : l' = l := h_inj (hc hl') hl heq
  rw [← h_eq]
  exact hl'

theorem clausePoly_eval_eq_zero_iff {S : LitSet} {c : Clause} {l : Literal}
  (h_inj : Set.InjOn enc (S : Set Literal)) (hc : c ⊆ S) (hl : l ∈ S) :
  (clausePoly enc c).eval (enc l) = 0 ↔ l ∈ c := by
  constructor
  · exact mem_of_clausePoly_eval_eq_zero h_inj hc hl
  · exact clausePoly_eval_mem

theorem clausePoly_eval_ne_zero_iff {S : LitSet} {c : Clause} {l : Literal}
  (h_inj : Set.InjOn enc S) (hc : c ⊆ S) (hl : l ∈ S) :
  (clausePoly enc c).eval (enc l) ≠ 0 ↔ l ∉ c :=
  (clausePoly_eval_eq_zero_iff h_inj hc hl).not

theorem litPoly_dvd_clausePoly_iff {S : LitSet} {c : Clause} {l : Literal}
  (h_inj : Set.InjOn enc (S : Set Literal)) (hc : c ⊆ S) (hl : l ∈ S) :
  litPoly enc l ∣ clausePoly enc c ↔ l ∈ c := by
  rw [litPoly_dvd_iff_eval_eq_zero,
      clausePoly_eval_eq_zero_iff h_inj hc hl]

theorem subset_of_clausePoly_dvd {S : LitSet} {c₁ c₂ : Clause}
  (h_inj : Set.InjOn enc (S : Set Literal)) (h₁ : c₁ ⊆ S) (h₂ : c₂ ⊆ S)
  (h_dvd : clausePoly enc c₁ ∣ clausePoly enc c₂) :
  c₁ ⊆ c₂ := by
  intro l hl
  have h_div : litPoly enc l ∣ clausePoly enc c₂ := by
    apply (litPoly_dvd_clausePoly hl).trans
    exact h_dvd
  rw [← litPoly_dvd_clausePoly_iff h_inj h₂ (h₁ hl)]
  exact h_div

theorem clausePoly_dvd_iff_subset {S : LitSet} {c₁ c₂ : Clause}
  (hinj : Set.InjOn enc (S : Set Literal)) (h₁ : c₁ ⊆ S) (h₂ : c₂ ⊆ S) :
  clausePoly enc c₁ ∣ clausePoly enc c₂ ↔ c₁ ⊆ c₂ := by
  constructor
  · exact subset_of_clausePoly_dvd hinj h₁ h₂
  · exact clausePoly_dvd_of_subset

theorem eq_of_clausePoly_eq {S : LitSet} {c₁ c₂ : Clause}
  (hinj : Set.InjOn enc (S : Set Literal)) (h₁ : c₁ ⊆ S) (h₂ : c₂ ⊆ S)
  (heq : clausePoly enc c₁ = clausePoly enc c₂) :
  c₁ = c₂ :=
  Finset.Subset.antisymm
    (subset_of_clausePoly_dvd hinj h₁ h₂ (heq ▸ dvd_refl _))
    (subset_of_clausePoly_dvd hinj h₂ h₁ (heq ▸ dvd_refl _))

theorem clausePoly_eq_iff {S : LitSet} {c₁ c₂ : Clause}
  (hinj : Set.InjOn enc (S : Set Literal)) (h₁ : c₁ ⊆ S) (h₂ : c₂ ⊆ S) :
  clausePoly enc c₁ = clausePoly enc c₂ ↔ c₁ = c₂ :=
  ⟨eq_of_clausePoly_eq hinj h₁ h₂, fun h => h ▸ rfl⟩

theorem subset_insert_of_clausePoly_dvd_mul_litPoly {S : LitSet} {c r : Clause} {p : Literal}
  (h_inj : Set.InjOn enc (S : Set Literal)) (hc : c ⊆ S) (hr : r ⊆ S) (hp : p ∈ S)
  (h_dvd : clausePoly enc c ∣ litPoly enc p * clausePoly enc r) :
  c ⊆ insert p r := by
  intro l hl
  have h0 : (litPoly enc p * clausePoly enc r).eval (enc l) = 0 := by
    rw [← litPoly_dvd_iff_eval_eq_zero]
    apply (litPoly_dvd_clausePoly hl).trans
    exact h_dvd
  rw [eval_mul, mul_eq_zero] at h0
  rw [Finset.mem_insert]
  rcases h0 with h0 | h0
  · left
    apply h_inj (hc hl) hp
    rw [← litPoly_eval_eq_zero]
    exact h0
  · right
    exact mem_of_clausePoly_eval_eq_zero h_inj hr (hc hl) h0

theorem clausePoly_dvd_mul_litPoly_iff {S : LitSet} {c r : Clause} {p : Literal}
  (hinj : Set.InjOn enc (S : Set Literal)) (hc : c ⊆ S) (hr : r ⊆ S) (hp : p ∈ S) :
  clausePoly enc c ∣ litPoly enc p * clausePoly enc r ↔ c ⊆ insert p r := by
  constructor
  · exact subset_insert_of_clausePoly_dvd_mul_litPoly hinj hc hr hp
  · exact clausePoly_dvd_mul_litPoly_of_subset

theorem disjoint_of_isCoprime_clausePoly {c₁ c₂ : Clause}
  (h_cop : IsCoprime (clausePoly enc c₁) (clausePoly enc c₂)) :
  Disjoint c₁ c₂ := by
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  have hunit : IsUnit (litPoly enc l) :=
    h_cop.isUnit_of_dvd' (litPoly_dvd_clausePoly hl₁) (litPoly_dvd_clausePoly hl₂)
  have hdeg := natDegree_eq_zero_of_isUnit hunit
  rw [litPoly_natDegree] at hdeg
  exact one_ne_zero hdeg

theorem clausePoly_isCoprime_iff_disjoint {S : LitSet} {c₁ c₂ : Clause}
  (hinj : Set.InjOn enc (S : Set Literal)) (h₁ : c₁ ⊆ S) (h₂ : c₂ ⊆ S) :
  IsCoprime (clausePoly enc c₁) (clausePoly enc c₂) ↔ Disjoint c₁ c₂ := by
  constructor
  · exact disjoint_of_isCoprime_clausePoly
  · intro hdisj
    unfold clausePoly
    refine IsCoprime.prod_left fun l₁ hl₁ => ?_
    refine IsCoprime.prod_right fun l₂ hl₂ => ?_
    apply litPoly_isCoprime_of_ne
    intro heq
    have h_eq : l₁ = l₂ := hinj (h₁ hl₁) (h₂ hl₂) heq
    have hl₂ : l₁ ∈ c₂ := by
      rw [h_eq]
      exact hl₂
    exact Finset.disjoint_left.mp hdisj hl₁ hl₂

end PolynomialEncoding

end Encoding

end LeanZKCEC
