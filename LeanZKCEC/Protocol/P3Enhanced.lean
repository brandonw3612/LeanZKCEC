import LeanZKCEC.Logic.TruthTable
import LeanZKCEC.Blueprint.Soundness
import LeanZKCEC.Protocol.Ideal

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

section P3Enhanced

variable {F : Type*} [Field F] [Fintype F]

def varLit (v : Variable) : Literal :=
  ⟨v, true⟩

def varLitSet (V : VarSet) : LitSet :=
  V.image varLit

noncomputable def varPoly (enc : Literal → F) (V : VarSet) : Polynomial F :=
  clausePoly enc (varLitSet V)

theorem varLit_injective : Function.Injective varLit := by
  intro v₁ v₂ h
  cases h
  rfl

@[simp]
theorem mem_varLitSet {V : VarSet} {v : Variable} :
  varLit v ∈ varLitSet V ↔ v ∈ V := by
  unfold varLitSet
  rw [Finset.mem_image]
  constructor
  · intro hv
    obtain ⟨v', hv', h_eq⟩ := hv
    rw [← varLit_injective h_eq]
    exact hv'
  · intro hv
    use v

theorem card_varLitSet {V : VarSet} :
  (varLitSet V).card = V.card :=
  Finset.card_image_of_injective V varLit_injective

theorem varLitSet_mono {V₁ V₂ : VarSet} (h : V₁ ⊆ V₂) :
  varLitSet V₁ ⊆ varLitSet V₂ :=
  Finset.image_subset_image h

theorem varLitSet_insert {v : Variable} {V : VarSet} :
  varLitSet (insert v V) = insert (varLit v) (varLitSet V) :=
  Finset.image_insert varLit v V

theorem varLitSet_subset_varLits {V : VarSet} :
  varLitSet V ⊆ varLits V := by
  intro l hl
  unfold varLitSet at hl
  rw [Finset.mem_image] at hl
  obtain ⟨v, hv, rfl⟩ := hl
  rw [mem_varLits]
  exact hv

omit [Fintype F] in
theorem varPoly_ne_zero {enc : Literal → F} {V : VarSet} :
  varPoly enc V ≠ 0 :=
  clausePoly_ne_zero

omit [Fintype F] in
theorem varPoly_natDegree {enc : Literal → F} {V : VarSet} :
  (varPoly enc V).natDegree = V.card := by
  unfold varPoly
  rw [clausePoly_natDegree, card_varLitSet]

omit [Fintype F] in
private theorem not_mem_of_isCoprime_varPoly {enc : Literal → F} {v : Variable} {V : VarSet}
  (h_cop : IsCoprime (litPoly enc (varLit v)) (varPoly enc V)) :
  v ∉ V := by
  intro hv
  obtain ⟨u, w, huw⟩ := h_cop
  have h_ev := congrArg (Polynomial.eval (enc (varLit v))) huw
  have h_l0 : (litPoly enc (varLit v)).eval (enc (varLit v)) = 0 := by
    simp [litPoly_eval]
  have h_v0 : (varPoly enc V).eval (enc (varLit v)) = 0 := by
    unfold varPoly
    exact clausePoly_eval_mem (mem_varLitSet.mpr hv)
  simp only [eval_add, eval_mul, eval_one, h_l0, h_v0, mul_zero, add_zero] at h_ev
  exact zero_ne_one h_ev

omit [Fintype F] in
private theorem disjoint_of_isCoprime_varPoly {enc : Literal → F} {V₁ V₂ : VarSet}
  (h_cop : IsCoprime (varPoly enc V₁) (varPoly enc V₂)) :
  Disjoint V₁ V₂ := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨u, w, huw⟩ := h_cop
  have h_ev := congrArg (Polynomial.eval (enc (varLit v))) huw
  have h₁ : (varPoly enc V₁).eval (enc (varLit v)) = 0 :=
    clausePoly_eval_mem (mem_varLitSet.mpr hv₁)
  have h₂ : (varPoly enc V₂).eval (enc (varLit v)) = 0 :=
    clausePoly_eval_mem (mem_varLitSet.mpr hv₂)
  simp only [eval_add, eval_mul, eval_one, h₁, h₂, mul_zero, add_zero] at h_ev
  exact zero_ne_one h_ev

omit [Fintype F] in
private theorem isCoprime_litPoly_varPoly_of_not_mem
  {enc : Literal → F} {S : LitSet} {v : Variable} {V : VarSet}
  (h_inj : Set.InjOn enc S)
  (hv_dom : varLit v ∈ S) (hV_dom : varLitSet V ⊆ S) (hv : v ∉ V) :
  IsCoprime (litPoly enc (varLit v)) (varPoly enc V) := by
  have h_sing : clausePoly enc ({varLit v} : LitSet) = litPoly enc (varLit v) := by
    simp [clausePoly]
  rw [← h_sing]
  unfold varPoly
  rw [clausePoly_isCoprime_iff_disjoint h_inj (Finset.singleton_subset_iff.mpr hv_dom) hV_dom]
  rw [Finset.disjoint_singleton_left, mem_varLitSet]
  exact hv

omit [Fintype F] in
private theorem isCoprime_varPoly_of_disjoint
  {enc : Literal → F} {S : LitSet} {V₁ V₂ : VarSet}
  (h_inj : Set.InjOn enc S)
  (h₁ : varLitSet V₁ ⊆ S) (h₂ : varLitSet V₂ ⊆ S) (h_disj : Disjoint V₁ V₂) :
  IsCoprime (varPoly enc V₁) (varPoly enc V₂) := by
  unfold varPoly
  rw [clausePoly_isCoprime_iff_disjoint h_inj h₁ h₂]
  rw [Finset.disjoint_left]
  intro l hl₁ hl₂
  unfold varLitSet at hl₁ hl₂
  rw [Finset.mem_image] at hl₁ hl₂
  obtain ⟨v₁, hv₁, rfl⟩ := hl₁
  obtain ⟨v₂, hv₂, h_eq⟩ := hl₂
  have h_v : v₂ = v₁ := varLit_injective h_eq
  rw [h_v] at hv₂
  exact Finset.disjoint_left.mp h_disj hv₁ hv₂

structure P3EnhancedGateWitness (F : Type*) [Semiring F] where
  gate : TTGate
  argQuotients : List (Polynomial F)
  uFresh : Polynomial F
  vFresh : Polynomial F

structure P3EnhancedWitness (F : Type*) [Semiring F] where
  gateWits : List (P3EnhancedGateWitness F)
  uIso : Polynomial F
  vIso : Polynomial F

def P3EnhancedWitness.gates (wit : P3EnhancedWitness F) : List TTGate :=
  wit.gateWits.map P3EnhancedGateWitness.gate

def P3EnhancedBindClauseDegOK (P : Params F) (c c' : Clause) : Prop :=
  c' ⊆ P.litDomain ∧ c.card ≤ P.degBound ∧ c'.card ≤ P.degBound

def P3EnhancedBindClauseEval (P : Params F) (c c' : Clause) (χ : F) : Prop :=
  (clausePoly P.enc c).eval χ = (clausePoly P.enc c').eval χ

def P3EnhancedBindDegOK (P : Params F) (secClauses : List Clause)
    (wit : P3EnhancedWitness F) : Prop :=
  List.Forall₂ (P3EnhancedBindClauseDegOK P) secClauses (ttTseitinGatesList wit.gates)

def P3EnhancedBindEval (P : Params F) (secClauses : List Clause)
    (wit : P3EnhancedWitness F) (χ : F) : Prop :=
  List.Forall₂ (fun c c' => P3EnhancedBindClauseEval P c c' χ)
    secClauses (ttTseitinGatesList wit.gates)

def P3EnhancedArgDegOK (P : Params F) (V : VarSet) (a : Variable) (q : Polynomial F) : Prop :=
  varLit a ∈ P.litDomain ∧ V.card ≤ P.degBound ∧ q.natDegree + 1 ≤ P.degBound

def P3EnhancedArgEval (P : Params F) (V : VarSet) (a : Variable) (q : Polynomial F)
    (χ : F) : Prop :=
  (varPoly P.enc V).eval χ = (litPoly P.enc (varLit a)).eval χ * q.eval χ

def P3EnhancedFreshDegOK (P : Params F) (V : VarSet)
    (gw : P3EnhancedGateWitness F) : Prop :=
  varLit gw.gate.out ∈ P.litDomain ∧
  gw.uFresh.natDegree + 1 ≤ P.degBound ∧
  gw.vFresh.natDegree + V.card ≤ P.degBound

def P3EnhancedFreshEval (P : Params F) (V : VarSet)
    (gw : P3EnhancedGateWitness F) (χ : F) : Prop :=
  BezoutEval (litPoly P.enc (varLit gw.gate.out)) (varPoly P.enc V) gw.uFresh gw.vFresh χ

def P3EnhancedDAGDegOK (P : Params F) : VarSet → List (P3EnhancedGateWitness F) → Prop
  | _, [] => True
  | V, gw :: rest =>
    List.Forall₂ (P3EnhancedArgDegOK P V) gw.gate.args gw.argQuotients ∧
    P3EnhancedFreshDegOK P V gw ∧
    P3EnhancedDAGDegOK P (insert gw.gate.out V) rest

def P3EnhancedDAGEval (P : Params F) : VarSet → List (P3EnhancedGateWitness F) → F → Prop
  | _, [], _ => True
  | V, gw :: rest, χ =>
    List.Forall₂ (fun a q => P3EnhancedArgEval P V a q χ) gw.gate.args gw.argQuotients ∧
    P3EnhancedFreshEval P V gw χ ∧
    P3EnhancedDAGEval P (insert gw.gate.out V) rest χ

def P3EnhancedIsoDegOK (P : Params F) (wit : P3EnhancedWitness F) : Prop :=
  wit.uIso.natDegree + (ttGateOutputs wit.gates).card ≤ P.degBound ∧
  wit.vIso.natDegree + (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound

def P3EnhancedIsoEval (P : Params F) (wit : P3EnhancedWitness F) (χ : F) : Prop :=
  BezoutEval (varPoly P.enc (ttGateOutputs wit.gates))
    (varPoly P.enc (P.I.Φpub.vars \ P.I.ioVars)) wit.uIso wit.vIso χ

def P3EnhancedDegOK (P : Params F) (secClauses : List Clause)
    (wit : P3EnhancedWitness F) : Prop :=
  varLitSet P.I.spec.inputs.toFinset ⊆ P.litDomain ∧
  P3EnhancedBindDegOK P secClauses wit ∧
  P3EnhancedDAGDegOK P P.I.spec.inputs.toFinset wit.gateWits ∧
  P3EnhancedIsoDegOK P wit

def P3EnhancedEval (P : Params F) (secClauses : List Clause)
    (wit : P3EnhancedWitness F) (χ : F) : Prop :=
  P3EnhancedBindEval P secClauses wit χ ∧
  P3EnhancedDAGEval P P.I.spec.inputs.toFinset wit.gateWits χ ∧
  P3EnhancedIsoEval P wit χ

def P3EnhancedVerify (P : Params F) (secClauses : List Clause)
    (wit : P3EnhancedWitness F) (χ : F) : Prop :=
  P3EnhancedDegOK P secClauses wit ∧ P3EnhancedEval P secClauses wit χ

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
  ∀ {i : ℕ},(hx : i < xs.length) → (hy : i < ys.length) → R xs[i] ys[i] := by
  induction h with
  | nil =>
    intro i hx _
    simp at hx
  | cons hr _ ih =>
    intro i hx hy
    cases i with
    | zero => exact hr
    | succ i => exact ih (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem prob_varHitEval_of_not_valid
  {enc : Literal → F} {V : VarSet} {a : Variable} {q : Polynomial F} {d : ℕ}
  (h_not : ¬ PolyHitWith enc (varLitSet V) (varLit a) q)
  (hd_V : V.card ≤ d) (hd_q : q.natDegree + 1 ≤ d) :
  prob (fun χ : F => (varPoly enc V).eval χ = (litPoly enc (varLit a)).eval χ * q.eval χ) ≤
    (d : ℚ) / (Fintype.card F : ℚ) := by
  have h_ne : varPoly enc V ≠ litPoly enc (varLit a) * q := h_not
  have h_deg_lhs : (varPoly enc V).natDegree ≤ d := by
    rw [varPoly_natDegree]
    exact hd_V
  have h_deg_rhs : (litPoly enc (varLit a) * q).natDegree ≤ d := by
    have h1 := natDegree_mul_le (p := litPoly enc (varLit a)) (q := q)
    rw [litPoly_natDegree] at h1
    omega
  have h_mono :
    prob (fun χ : F => (varPoly enc V).eval χ = (litPoly enc (varLit a)).eval χ * q.eval χ) ≤
    prob (fun χ : F => (varPoly enc V).eval χ = (litPoly enc (varLit a) * q).eval χ) := by
    apply prob_mono
    intro χ hχ
    simpa [eval_mul] using hχ
  exact h_mono.trans (prob_eval_eq_le_of_deg h_ne h_deg_lhs h_deg_rhs)

private theorem exists_dagWitness_of_wf
  {P : Params F} :
  ∀ {gl : List TTGate} {V : VarSet},
    TTGatesWellFormed V gl →
    varLitSet (V ∪ ttGateOutputs gl) ⊆ P.litDomain →
    (V ∪ ttGateOutputs gl).card + 1 ≤ P.degBound →
    ∃ gws : List (P3EnhancedGateWitness F),
      gws.map P3EnhancedGateWitness.gate = gl ∧
      P3EnhancedDAGDegOK P V gws ∧
      ∀ {χ : F}, P3EnhancedDAGEval P V gws χ := by
  intro gl
  induction gl with
  | nil =>
    intro V _ _ _
    use []
    simp_all
    constructor
    · trivial
    · intros
      trivial
  | cons g rest ih =>
    intro V h_wf h_dom h_deg
    obtain ⟨h_args, h_out, h_rest⟩ := h_wf
    have h_union_eq : V ∪ ttGateOutputs (g :: rest) =
        insert g.out V ∪ ttGateOutputs rest := by
      ext v
      simp [ttGateOutputs]
    have hV_sub : V ⊆ V ∪ ttGateOutputs (g :: rest) := Finset.subset_union_left
    have hV_dom : varLitSet V ⊆ P.litDomain := (varLitSet_mono hV_sub).trans h_dom
    have hg_out_mem : g.out ∈ V ∪ ttGateOutputs (g :: rest) := by
      rw [h_union_eq]
      exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
    have hg_out_dom : varLit g.out ∈ P.litDomain :=
      h_dom (mem_varLitSet.mpr hg_out_mem)
    have hV_card : V.card ≤ (V ∪ ttGateOutputs (g :: rest)).card :=
      Finset.card_le_card hV_sub
    have h_each_arg : ∀ {a}, a ∈ g.args →
        ∃ q : Polynomial F,
          P3EnhancedArgDegOK P V a q ∧
          ∀ {χ : F}, P3EnhancedArgEval P V a q χ := by
      intro a ha
      have haV : a ∈ V := h_args ha
      have ha_lit_mem : varLit a ∈ varLitSet V := mem_varLitSet.mpr haV
      let q : Polynomial F := clausePoly P.enc ((varLitSet V).erase (varLit a))
      have h_hit : PolyHitWith P.enc (varLitSet V) (varLit a) q :=
        polyHitWith_of_mem ha_lit_mem
      have hq_deg : q.natDegree + 1 = V.card := by
        have h1 := h_hit.natDegree
        rw [card_varLitSet] at h1
        exact h1
      use q
      constructor
      · refine ⟨hV_dom ha_lit_mem, ?_, ?_⟩ <;> omega
      · intro χ
        exact h_hit.eval χ
    obtain ⟨qs, hqs⟩ := exists_forall₂_of_forall h_each_arg
    have h_cop_fresh : IsCoprime (litPoly P.enc (varLit g.out)) (varPoly P.enc V) :=
      isCoprime_litPoly_varPoly_of_not_mem P.enc_injOn hg_out_dom hV_dom h_out
    obtain ⟨uF, vF, h_fresh_wit, huF_deg, hvF_deg⟩ :=
      exists_bezout_natDegree_le varPoly_ne_zero h_cop_fresh
    rw [varPoly_natDegree] at huF_deg
    rw [litPoly_natDegree] at hvF_deg
    have h_dom_rest : varLitSet (insert g.out V ∪ ttGateOutputs rest) ⊆ P.litDomain := by
      rw [← h_union_eq]
      exact h_dom
    have h_deg_rest : (insert g.out V ∪ ttGateOutputs rest).card + 1 ≤ P.degBound := by
      rw [← h_union_eq]
      exact h_deg
    obtain ⟨gws_rest, h_map_rest, h_deg_gw_rest, h_eval_gw_rest⟩ :=
      ih h_rest h_dom_rest h_deg_rest
    let gw : P3EnhancedGateWitness F := ⟨g, qs, uF, vF⟩
    refine ⟨gw :: gws_rest, ?_, ?_, ?_⟩
    · simp [gw, h_map_rest]
    · refine ⟨?_, ?_, h_deg_gw_rest⟩
      · exact hqs.imp fun _ _ h => h.left
      · dsimp [P3EnhancedFreshDegOK, gw]
        refine ⟨hg_out_dom, ?_, ?_⟩ <;> omega
    · intro χ
      refine ⟨?_, ?_, h_eval_gw_rest⟩
      · exact hqs.imp fun _ _ h => h.right
      · exact h_fresh_wit.eval

theorem exists_p3EnhancedWitness_of_wf
  {P : Params F} {gates : List TTGate}
  (h_wf : TTGatesWellFormed P.I.spec.inputs.toFinset gates)
  (h_disj : Disjoint (ttGateOutputs gates) (P.I.Φpub.vars \ P.I.ioVars))
  (h_dom : varLits (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates) ⊆ P.litDomain)
  (h_deg_dag : (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates).card + 1 ≤ P.degBound)
  (h_deg_iso : (ttGateOutputs gates).card + (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound)
  (h_deg_args : ∀ {g}, g ∈ gates → g.args.length + 1 ≤ P.degBound) :
  ∃ wit : P3EnhancedWitness F,
    ∀ {χ : F}, P3EnhancedVerify P (ttTseitinGatesList gates) wit χ := by
  have h_all_varLit_dom :
      varLitSet (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates) ⊆ P.litDomain :=
    varLitSet_subset_varLits.trans h_dom
  obtain ⟨gws, h_map, h_dag_deg, h_dag_eval⟩ :=
    exists_dagWitness_of_wf h_wf h_all_varLit_dom h_deg_dag
  have h_out_dom : varLitSet (ttGateOutputs gates) ⊆ P.litDomain :=
    (varLitSet_mono Finset.subset_union_right).trans h_all_varLit_dom
  have h_forbid_dom : varLitSet (P.I.Φpub.vars \ P.I.ioVars) ⊆ P.litDomain :=
    varLitSet_subset_varLits.trans P.forbid_in_domain
  have h_cop_iso :
      IsCoprime (varPoly P.enc (ttGateOutputs gates))
        (varPoly P.enc (P.I.Φpub.vars \ P.I.ioVars)) :=
    isCoprime_varPoly_of_disjoint P.enc_injOn h_out_dom h_forbid_dom h_disj
  obtain ⟨uI, vI, h_iso_wit, huI_deg, hvI_deg⟩ :=
    exists_bezout_natDegree_le varPoly_ne_zero h_cop_iso
  rw [varPoly_natDegree] at huI_deg hvI_deg
  let wit : P3EnhancedWitness F := ⟨gws, uI, vI⟩
  have h_gates_eq : wit.gates = gates := h_map
  have h_bind_deg : P3EnhancedBindDegOK P (ttTseitinGatesList gates) wit := by
    unfold P3EnhancedBindDegOK
    rw [h_gates_eq, List.forall₂_same]
    intro c hc
    have hc_fin : c ∈ ttTseitinGates gates := List.mem_toFinset.mpr hc
    have hc_dom : c ⊆ P.litDomain := by
      apply (clause_subset_varLits ?_).trans h_dom
      exact (CNF.clause_vars_subset hc_fin).trans h_wf.vars_ttTseitinGates_subset
    unfold ttTseitinGatesList at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨g, hg, hc_g⟩ := hc
    unfold TTGate.clausesList at hc_g
    rw [List.mem_map] at hc_g
    obtain ⟨bs, _, rfl⟩ := hc_g
    have hc_card : (g.rowClause bs).card ≤ P.degBound :=
      TTGate.rowClause_card_le.trans (h_deg_args hg)
    exact ⟨hc_dom, hc_card, hc_card⟩
  have h_bind_eval : ∀ {χ : F}, P3EnhancedBindEval P (ttTseitinGatesList gates) wit χ := by
    intro χ
    unfold P3EnhancedBindEval
    rw [h_gates_eq, List.forall₂_same]
    intro c _
    rfl
  use wit
  intro χ
  constructor
  · refine ⟨(varLitSet_mono Finset.subset_union_left).trans h_all_varLit_dom,
            h_bind_deg, h_dag_deg, ?_⟩
    dsimp [P3EnhancedIsoDegOK, wit]
    rw [h_gates_eq]
    constructor <;> omega
  · refine ⟨h_bind_eval, h_dag_eval, ?_⟩
    dsimp [P3EnhancedIsoEval]
    rw [h_gates_eq]
    exact h_iso_wit.eval

theorem p3Enhanced_complete
  {P : Params F} {gates : List TTGate}
  (h_wf : TTGatesWellFormed P.I.spec.inputs.toFinset gates)
  (h_disj : Disjoint (ttGateOutputs gates) (P.I.Φpub.vars \ P.I.ioVars))
  (h_dom : varLits (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates) ⊆ P.litDomain)
  (h_deg_dag : (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates).card + 1 ≤ P.degBound)
  (h_deg_iso : (ttGateOutputs gates).card + (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound)
  (h_deg_args : ∀ {g}, g ∈ gates → g.args.length + 1 ≤ P.degBound) :
  ∃ wit : P3EnhancedWitness F,
    prob (P3EnhancedVerify P (ttTseitinGatesList gates) wit) = 1 := by
  obtain ⟨wit, hwit⟩ :=
    exists_p3EnhancedWitness_of_wf h_wf h_disj h_dom h_deg_dag h_deg_iso h_deg_args
  use wit
  apply prob_of_forall
  intro χ
  exact hwit

private theorem prob_dagEval_of_not_wf
  {P : Params F} :
  ∀ {gws : List (P3EnhancedGateWitness F)} {V : VarSet},
    varLitSet V ⊆ P.litDomain →
    P3EnhancedDAGDegOK P V gws →
    ¬ TTGatesWellFormed V (gws.map P3EnhancedGateWitness.gate) →
    prob (P3EnhancedDAGEval P V gws) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  intro gws
  induction gws with
  | nil =>
    intro V _ _ h_not_wf
    exact False.elim (h_not_wf trivial)
  | cons gw rest ih =>
    intro V hV_dom h_deg h_not_wf
    obtain ⟨h_args_deg, h_fresh_deg, h_rest_deg⟩ := h_deg
    simp only [List.map_cons, TTGatesWellFormed] at h_not_wf
    by_cases h_args_ok : ∀ {a}, a ∈ gw.gate.args → a ∈ V
    · by_cases h_out_ok : gw.gate.out ∉ V
      · have h_rest_not_wf :
            ¬ TTGatesWellFormed (insert gw.gate.out V) (rest.map P3EnhancedGateWitness.gate) := by
          intro h_rwf
          exact h_not_wf ⟨h_args_ok, h_out_ok, h_rwf⟩
        have hV'_dom : varLitSet (insert gw.gate.out V) ⊆ P.litDomain := by
          rw [varLitSet_insert]
          exact Finset.insert_subset h_fresh_deg.left hV_dom
        have h_mono :
            prob (P3EnhancedDAGEval P V (gw :: rest)) ≤
            prob (P3EnhancedDAGEval P (insert gw.gate.out V) rest) := by
          apply prob_mono
          intro χ hχ
          exact hχ.right.right
        exact h_mono.trans (ih hV'_dom h_rest_deg h_rest_not_wf)
      · have h_not_cop :
            ¬ IsCoprime (litPoly P.enc (varLit gw.gate.out)) (varPoly P.enc V) := by
          intro h_cop
          exact h_out_ok (not_mem_of_isCoprime_varPoly h_cop)
        have h_du :
            gw.uFresh.natDegree + (litPoly P.enc (varLit gw.gate.out)).natDegree ≤
              P.degBound := by
          rw [litPoly_natDegree]
          exact h_fresh_deg.right.left
        have h_dv : gw.vFresh.natDegree + (varPoly P.enc V).natDegree ≤ P.degBound := by
          rw [varPoly_natDegree]
          exact h_fresh_deg.right.right
        have h_mono :
            prob (P3EnhancedDAGEval P V (gw :: rest)) ≤
            prob (fun χ : F =>
              BezoutEval (litPoly P.enc (varLit gw.gate.out)) (varPoly P.enc V)
                gw.uFresh gw.vFresh χ) := by
          apply prob_mono
          intro χ hχ
          exact hχ.right.left
        exact h_mono.trans (prob_bezoutEval_of_not_coprime h_not_cop h_du h_dv)
    · push Not at h_args_ok
      obtain ⟨a, ha_mem, ha_not_in_V⟩ := h_args_ok
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha_mem
      have h_len : gw.gate.args.length = gw.argQuotients.length := h_args_deg.length_eq
      have hi_q : i < gw.argQuotients.length := by
        rw [h_len] at hi
        exact hi
      let q : Polynomial F := gw.argQuotients[i]
      have h_arg_deg_i : P3EnhancedArgDegOK P V gw.gate.args[i] q :=
        forall₂_getElem h_args_deg hi hi_q
      have h_not_hit : ¬ PolyHitWith P.enc (varLitSet V) (varLit gw.gate.args[i]) q := by
        intro h_hit
        have h_in_lit : varLit gw.gate.args[i] ∈ varLitSet V :=
          mem_of_clausePoly_eval_eq_zero P.enc_injOn hV_dom h_arg_deg_i.left h_hit.eval_eq_zero
        exact ha_not_in_V (mem_varLitSet.mp h_in_lit)
      have h_mono :
          prob (P3EnhancedDAGEval P V (gw :: rest)) ≤
          prob (fun χ : F =>
            (varPoly P.enc V).eval χ =
              (litPoly P.enc (varLit gw.gate.args[i])).eval χ * q.eval χ) := by
        apply prob_mono
        intro χ hχ
        exact forall₂_getElem hχ.left hi hi_q
      exact h_mono.trans
        (prob_varHitEval_of_not_valid h_not_hit h_arg_deg_i.right.left h_arg_deg_i.right.right)

theorem p3Enhanced_sound
  {P : Params F} {secClauses : List Clause} {wit : P3EnhancedWitness F}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_bad : ¬ (Blueprint.Total P.I secClauses.toFinset ∧
              CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars)) :
  prob (P3EnhancedVerify P secClauses wit) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  by_cases h_deg : P3EnhancedDegOK P secClauses wit
  · obtain ⟨h_in_dom, h_bind_deg, h_dag_deg, h_iso_deg⟩ := h_deg
    by_cases h_eq_list : secClauses = ttTseitinGatesList wit.gates
    · by_cases h_wf : TTGatesWellFormed P.I.spec.inputs.toFinset wit.gates
      · by_cases h_disj : Disjoint (ttGateOutputs wit.gates) (P.I.Φpub.vars \ P.I.ioVars)
        · exfalso
          apply h_bad
          have h_cnf_eq : secClauses.toFinset = ttTseitinGates wit.gates := by
            rw [h_eq_list]
            rfl
          constructor
          · intro ω
            rw [h_cnf_eq]
            exact h_wf.total
          · intro v hv
            rw [h_cnf_eq, Finset.mem_inter] at hv
            obtain ⟨hv_sec, hv_pub⟩ := hv
            have hv_wire : v ∈ P.I.spec.inputs.toFinset ∪ ttGateOutputs wit.gates :=
              h_wf.vars_ttTseitinGates_subset hv_sec
            rw [Finset.mem_union] at hv_wire
            rcases hv_wire with hv_in | hv_out
            · exact Finset.mem_union_left _ hv_in
            · by_contra hv_not_io
              have hv_forbid : v ∈ P.I.Φpub.vars \ P.I.ioVars :=
                Finset.mem_sdiff.mpr ⟨hv_pub, hv_not_io⟩
              exact Finset.disjoint_left.mp h_disj hv_out hv_forbid
        · have h_not_cop :
              ¬ IsCoprime (varPoly P.enc (ttGateOutputs wit.gates))
                  (varPoly P.enc (P.I.Φpub.vars \ P.I.ioVars)) := by
            intro h_cop
            exact h_disj (disjoint_of_isCoprime_varPoly h_cop)
          have h_du :
              wit.uIso.natDegree + (varPoly P.enc (ttGateOutputs wit.gates)).natDegree ≤
                P.degBound := by
            rw [varPoly_natDegree]
            exact h_iso_deg.left
          have h_dv :
              wit.vIso.natDegree + (varPoly P.enc (P.I.Φpub.vars \ P.I.ioVars)).natDegree ≤
                P.degBound := by
            rw [varPoly_natDegree]
            exact h_iso_deg.right
          have h_mono :
              prob (P3EnhancedVerify P secClauses wit) ≤
              prob (fun χ : F =>
                BezoutEval (varPoly P.enc (ttGateOutputs wit.gates))
                  (varPoly P.enc (P.I.Φpub.vars \ P.I.ioVars)) wit.uIso wit.vIso χ) := by
            apply prob_mono
            intro χ hχ
            exact hχ.right.right.right
          exact h_mono.trans (prob_bezoutEval_of_not_coprime h_not_cop h_du h_dv)
      · have h_mono :
            prob (P3EnhancedVerify P secClauses wit) ≤
            prob (P3EnhancedDAGEval P P.I.spec.inputs.toFinset wit.gateWits) := by
          apply prob_mono
          intro χ hχ
          exact hχ.right.right.left
        exact h_mono.trans (prob_dagEval_of_not_wf h_in_dom h_dag_deg h_wf)
    · have h_len : secClauses.length = (ttTseitinGatesList wit.gates).length :=
        h_bind_deg.length_eq
      have h_diff : ∃ i : ℕ, ∃ hi : i < secClauses.length,
          ∃ hi' : i < (ttTseitinGatesList wit.gates).length,
          secClauses[i] ≠ (ttTseitinGatesList wit.gates)[i] := by
        by_contra h_all
        push Not at h_all
        apply h_eq_list
        exact List.ext_getElem h_len fun i hi hi' => h_all i hi hi'
      obtain ⟨i, hi, hi', h_ne_c⟩ := h_diff
      have h_bind_i : P3EnhancedBindClauseDegOK P secClauses[i] (ttTseitinGatesList wit.gates)[i] :=
        forall₂_getElem h_bind_deg hi hi'
      have h_c_dom : secClauses[i] ⊆ P.litDomain := h_dom (List.getElem_mem hi)
      have h_ne_poly :
          clausePoly P.enc secClauses[i] ≠
            clausePoly P.enc (ttTseitinGatesList wit.gates)[i] := by
        intro h_eq_poly
        exact h_ne_c (eq_of_clausePoly_eq P.enc_injOn h_c_dom h_bind_i.left h_eq_poly)
      have h_d1 : (clausePoly P.enc secClauses[i]).natDegree ≤ P.degBound := by
        rw [clausePoly_natDegree]
        exact h_bind_i.right.left
      have h_d2 :
          (clausePoly P.enc (ttTseitinGatesList wit.gates)[i]).natDegree ≤ P.degBound := by
        rw [clausePoly_natDegree]
        exact h_bind_i.right.right
      have h_mono :
          prob (P3EnhancedVerify P secClauses wit) ≤
          prob (fun χ : F =>
            (clausePoly P.enc secClauses[i]).eval χ =
              (clausePoly P.enc (ttTseitinGatesList wit.gates)[i]).eval χ) := by
        apply prob_mono
        intro χ hχ
        exact forall₂_getElem hχ.right.left hi hi'
      exact h_mono.trans (prob_eval_eq_le_of_deg h_ne_poly h_d1 h_d2)
  · apply prob_le_div_of_false
    intro χ hχ
    exact h_deg hχ.left

theorem total_and_isolated_of_p3Enhanced_prob_gt
  {P : Params F} {secClauses : List Clause} {wit : P3EnhancedWitness F}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) <
            prob (P3EnhancedVerify P secClauses wit)) :
  Blueprint.Total P.I secClauses.toFinset ∧
  CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars := by
  by_contra h_bad
  exact not_lt_of_ge (p3Enhanced_sound h_dom h_bad) h_prob

theorem implements_of_p2_and_p3Enhanced_prob_gt
  {P : Params F} {secClauses : List Clause} {wit : P3EnhancedWitness F}
  (hI : P.I.WellFormed)
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_P2 : (P.I.Φpub ∪ secClauses.toFinset).Unsatisfiable)
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) <
            prob (P3EnhancedVerify P secClauses wit)) :
  Blueprint.Implements P.I secClauses.toFinset := by
  obtain ⟨h_total, h_iso⟩ := total_and_isolated_of_p3Enhanced_prob_gt h_dom h_prob
  exact Blueprint.sound hI h_P2 h_iso h_total

end P3Enhanced

end Protocol

end LeanZKCEC
