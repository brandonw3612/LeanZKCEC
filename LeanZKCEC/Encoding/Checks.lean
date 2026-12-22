import LeanZKCEC.Encoding.Poly

namespace LeanZKCEC

namespace Encoding

open Polynomial


def varLits (V : VarSet) : LitSet :=
  V.biUnion fun v => {⟨v, true⟩, ⟨v, false⟩}

@[simp]
theorem mem_varLits {V : VarSet} {l : Literal} :
  l ∈ varLits V ↔ l.var ∈ V := by
  unfold varLits
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv, hl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> exact hv
  · intro hv
    refine ⟨l.var, hv, ?_⟩
    obtain ⟨v, p⟩ := l
    cases p <;> simp

theorem varLits_neg_mem {V : VarSet} {l : Literal} (h : l ∈ varLits V) :
  l.neg ∈ varLits V := by
  rw [mem_varLits] at *
  exact h

theorem varLits_mono {V₁ V₂ : VarSet} (h : V₁ ⊆ V₂) :
  varLits V₁ ⊆ varLits V₂ := by
  intro l hl
  rw [mem_varLits] at *
  exact h hl

theorem clause_subset_varLits {c : Clause} {V : VarSet} (h : c.vars ⊆ V) :
  c ⊆ varLits V := by
  intro l hl
  rw [mem_varLits]
  exact h (Clause.vars_mem_vars hl)

theorem cnf_clause_subset_varLits {Φ : CNF} {V : VarSet} (h : Φ.vars ⊆ V) :
  ∀ c ∈ Φ, c ⊆ varLits V := by
  intro c hc
  apply clause_subset_varLits
  apply (CNF.clause_vars_subset hc).trans
  exact h

theorem trueLiterals_subset_varLits {ω : Assignment} {V : VarSet} :
  trueLiterals ω V ⊆ varLits V := by
  intro l hl
  unfold trueLiterals at hl
  rw [Finset.mem_image] at hl
  obtain ⟨v, hv, rfl⟩ := hl
  rw [mem_varLits]
  exact hv

theorem card_varLits {V : VarSet} :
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

section PolyChecks

variable {F : Type*} [Field F] {enc : Literal → F}

def PolyHitWith (enc : Literal → F) (c : Clause) (l : Literal) (q : Polynomial F) : Prop :=
  clausePoly enc c = litPoly enc l * q

theorem PolyHitWith.eval_eq_zero {c : Clause} {l : Literal} {q : Polynomial F}
  (h : PolyHitWith enc c l q) :
  (clausePoly enc c).eval (enc l) = 0 := by
  rw [h, eval_mul, litPoly_eval, sub_self, zero_mul]

theorem PolyHitWith.eval {c : Clause} {l : Literal} {q : Polynomial F}
  (h : PolyHitWith enc c l q) (χ : F) :
  (clausePoly enc c).eval χ = (litPoly enc l).eval χ * q.eval χ := by
  have h_ev := congrArg (Polynomial.eval χ) h
  simp [eval_mul, h_ev]

theorem PolyHitWith.q_ne_zero {c : Clause} {l : Literal} {q : Polynomial F}
  (h : PolyHitWith enc c l q) :
  q ≠ 0 := by
  intro hq
  have h0 : clausePoly enc c = 0 := by
    rw [h, hq, mul_zero]
  exact clausePoly_ne_zero h0

theorem PolyHitWith.natDegree {c : Clause} {l : Literal} {q : Polynomial F}
  (h : PolyHitWith enc c l q) :
  q.natDegree + 1 = c.card := by
  have hdeg := congrArg Polynomial.natDegree h
  rw [clausePoly_natDegree,
      natDegree_mul litPoly_ne_zero h.q_ne_zero,
      litPoly_natDegree] at hdeg
  omega

theorem polyHitWith_of_mem {c : Clause} {l : Literal} (hl : l ∈ c) :
  PolyHitWith enc c l (clausePoly enc (c.erase l)) :=
  (clausePoly_erase hl).symm

def PolyHitting (enc : Literal → F) (W : LitSet) (Φ : CNF) : Prop :=
  ∀ c ∈ Φ, ∃ l ∈ W, (clausePoly enc c).eval (enc l) = 0

def PolyConsistent (enc : Literal → F) (W : LitSet) : Prop :=
  ∀ l ∈ W, (clausePoly enc W).eval (enc l.neg) ≠ 0

def PolySatCheck (enc : Literal → F) (W : LitSet) (Φ : CNF) : Prop :=
  PolyConsistent enc W ∧ PolyHitting enc W Φ

theorem PolyConsistent.toConsistent {W : LitSet}
  (h : PolyConsistent enc W) :
  W.Consistent := by
  intro l hl hneg
  apply h l hl
  apply clausePoly_eval_mem
  exact hneg

theorem polyConsistent_of_consistent {S : LitSet} {W : LitSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (hW : W ⊆ S) (hW_neg : ∀ l ∈ W, l.neg ∈ S)
  (h_cons : W.Consistent) :
  PolyConsistent enc W := by
  intro l hl
  rw [clausePoly_eval_ne_zero_iff h_inj hW (hW_neg l hl)]
  exact h_cons hl

theorem polyConsistent_iff_consistent {S : LitSet} {W : LitSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (hW : W ⊆ S) (hW_neg : ∀ l ∈ W, l.neg ∈ S) :
  PolyConsistent enc W ↔ W.Consistent := by
  constructor
  · exact PolyConsistent.toConsistent
  · exact polyConsistent_of_consistent h_inj hW hW_neg

theorem consistent_iff_disjoint_neg {W : LitSet} :
  W.Consistent ↔ Disjoint W (W.image Literal.neg) := by
  rw [Finset.disjoint_left]
  constructor
  · intro h_cons l hl h_img
    rw [Finset.mem_image] at h_img
    obtain ⟨l', hl', h_eq⟩ := h_img
    have h_l_neg : l'.neg ∈ W := h_eq ▸ hl
    exact h_cons hl' h_l_neg
  · intro h_disj l hl h_neg
    apply h_disj h_neg
    rw [Finset.mem_image]
    exact ⟨l, hl, rfl⟩

theorem isCoprime_neg_iff_consistent {S : LitSet} {W : LitSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (hW : W ⊆ S) (hW_neg : ∀ {l}, l ∈ W → l.neg ∈ S) :
  IsCoprime (clausePoly enc W) (clausePoly enc (W.image Literal.neg)) ↔ W.Consistent := by
  have h_img : W.image Literal.neg ⊆ S := by
    intro l hl
    rw [Finset.mem_image] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact hW_neg hl'
  rw [clausePoly_isCoprime_iff_disjoint h_inj hW h_img, ← consistent_iff_disjoint_neg]

theorem PolySatCheck.satisfiable {S : LitSet} {W : LitSet} {Φ : CNF}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (hΦ : ∀ c ∈ Φ, c ⊆ S) (hW : W ⊆ S)
  (h : PolySatCheck enc W Φ) :
  Φ.Satisfiable := by
  obtain ⟨h_cons, h_hit⟩ := h
  apply CNF.satisfiable_of_hitting h_cons.toConsistent
  intro c hc
  obtain ⟨l, hlW, h0⟩ := h_hit c hc
  exact ⟨l, mem_of_clausePoly_eval_eq_zero h_inj (hΦ c hc) (hW hlW) h0, hlW⟩

theorem exists_polySatCheck_of_satisfiable {V : VarSet} {S : LitSet} {Φ : CNF}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (hV : varLits V ⊆ S) (hΦ : Φ.vars ⊆ V)
  (h_sat : Φ.Satisfiable) :
  ∃ W ⊆ varLits V, PolySatCheck enc W Φ := by
  obtain ⟨ω, hω⟩ := h_sat
  use trueLiterals ω V
  constructor
  · exact trueLiterals_subset_varLits
  constructor
  · apply polyConsistent_of_consistent h_inj
    · exact trueLiterals_subset_varLits.trans hV
    · intro l hl
      exact hV (varLits_neg_mem (trueLiterals_subset_varLits hl))
    · exact consistent_trueLiterals ω V
  · intro c hc
    obtain ⟨l, hlc, hlW⟩ := hit_trueLiterals hω hΦ hc
    exact ⟨l, hlW, clausePoly_eval_mem hlc⟩

def PolyIsolated (enc : Literal → F) (Φsec : CNF) (forbid : VarSet) : Prop :=
  ∀ c ∈ Φsec, ∀ l ∈ varLits forbid, (clausePoly enc c).eval (enc l) ≠ 0

def PolyIsolatedCoprime (enc : Literal → F) (Φsec : CNF) (forbid : VarSet) : Prop :=
  ∀ c ∈ Φsec, IsCoprime (clausePoly enc c) (clausePoly enc (varLits forbid))

theorem PolyIsolatedCoprime.toPolyIsolated {Φsec : CNF} {forbid : VarSet}
  (h : PolyIsolatedCoprime enc Φsec forbid) :
  PolyIsolated enc Φsec forbid := by
  intro c hc l hl h0
  obtain ⟨u, v, huv⟩ := h c hc
  have h_ev := congrArg (Polynomial.eval (enc l)) huv
  simp only [eval_add, eval_mul, eval_one, h0, mul_zero, zero_add,
             clausePoly_eval_mem hl] at h_ev
  exact zero_ne_one h_ev

theorem PolyIsolated.isolated {Φsec Φpub : CNF} {VIO : VarSet}
  (h : PolyIsolated enc Φsec (Φpub.vars \ VIO)) :
  Φsec.vars ∩ Φpub.vars ⊆ VIO := by
  intro v hv
  rw [Finset.mem_inter] at hv
  obtain ⟨hv_sec, hv_pub⟩ := hv
  by_contra hv_io
  have hv_forbid : v ∈ Φpub.vars \ VIO := Finset.mem_sdiff.mpr ⟨hv_pub, hv_io⟩
  rw [CNF.mem_vars] at hv_sec
  obtain ⟨c, hc, hv_c⟩ := hv_sec
  rw [Clause.mem_vars] at hv_c
  obtain ⟨l, hlc, rfl⟩ := hv_c
  have hl_forbid : l ∈ varLits (Φpub.vars \ VIO) := mem_varLits.mpr hv_forbid
  exact h c hc l hl_forbid (clausePoly_eval_mem hlc)

theorem PolyIsolatedCoprime.isolated {Φsec Φpub : CNF} {VIO : VarSet}
  (h : PolyIsolatedCoprime enc Φsec (Φpub.vars \ VIO)) :
  Φsec.vars ∩ Φpub.vars ⊆ VIO :=
  h.toPolyIsolated.isolated

theorem polyIsolatedCoprime_of_isolated {S : LitSet} {Φsec Φpub : CNF} {VIO : VarSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (h_sec : ∀ c ∈ Φsec, c ⊆ S)
  (h_forbid : varLits (Φpub.vars \ VIO) ⊆ S)
  (h_iso : Φsec.vars ∩ Φpub.vars ⊆ VIO) :
  PolyIsolatedCoprime enc Φsec (Φpub.vars \ VIO) := by
  intro c hc
  rw [clausePoly_isCoprime_iff_disjoint h_inj (h_sec c hc) h_forbid, Finset.disjoint_left]
  intro l hlc hl_forbid
  rw [mem_varLits, Finset.mem_sdiff] at hl_forbid
  obtain ⟨hp, h_vio⟩ := hl_forbid
  have hv_sec : l.var ∈ Φsec.vars :=
    CNF.mem_vars.mpr ⟨c, hc, Clause.vars_mem_vars hlc⟩
  exact h_vio (h_iso (Finset.mem_inter.mpr ⟨hv_sec, hp⟩))

theorem polyIsolated_of_isolated {S : LitSet} {Φsec Φpub : CNF} {VIO : VarSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (h_sec : ∀ c ∈ Φsec, c ⊆ S)
  (h_forbid : varLits (Φpub.vars \ VIO) ⊆ S)
  (h_iso : Φsec.vars ∩ Φpub.vars ⊆ VIO) :
  PolyIsolated enc Φsec (Φpub.vars \ VIO) :=
  (polyIsolatedCoprime_of_isolated h_inj h_sec h_forbid h_iso).toPolyIsolated

theorem polyIsolated_iff_isolated {S : LitSet} {Φsec Φpub : CNF} {VIO : VarSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (h_sec : ∀ c ∈ Φsec, c ⊆ S)
  (h_forbid : varLits (Φpub.vars \ VIO) ⊆ S) :
  PolyIsolated enc Φsec (Φpub.vars \ VIO) ↔ Φsec.vars ∩ Φpub.vars ⊆ VIO := by
  constructor
  · exact PolyIsolated.isolated
  · exact polyIsolated_of_isolated h_inj h_sec h_forbid

theorem polyIsolatedCoprime_iff_isolated {S : LitSet} {Φsec Φpub : CNF} {VIO : VarSet}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (h_sec : ∀ c ∈ Φsec, c ⊆ S)
  (h_forbid : varLits (Φpub.vars \ VIO) ⊆ S) :
  PolyIsolatedCoprime enc Φsec (Φpub.vars \ VIO) ↔ Φsec.vars ∩ Φpub.vars ⊆ VIO := by
  constructor
  · exact PolyIsolatedCoprime.isolated
  · exact polyIsolatedCoprime_of_isolated h_inj h_sec h_forbid

end PolyChecks

end Encoding

end LeanZKCEC
