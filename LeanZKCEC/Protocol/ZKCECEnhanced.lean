import Mathlib.Algebra.Order.Archimedean.Basic

import LeanZKCEC.Blueprint.Soundness
import LeanZKCEC.Protocol.P2
import LeanZKCEC.Protocol.P3Enhanced

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

section ZKCECEnhanced

variable {F : Type*} [Field F] [Fintype F]

structure ZKCECEnhancedTranscript (F : Type*) [Semiring F] where
  secClauses : List Clause
  p2 : P2Witness F
  p3 : P3EnhancedWitness F

def ZKCECEnhancedVerify (P : Params F) (tr : ZKCECEnhancedTranscript F) (χ : F) : Prop :=
  (∀ {c}, c ∈ tr.secClauses → c ⊆ P.litDomain) ∧
  P2Verify P tr.secClauses tr.p2 χ ∧
  P3EnhancedVerify P tr.secClauses tr.p3 χ

theorem exists_zkcecEnhancedTranscript_of_polyRefutation
  {P : Params F} {gates : List TTGate} {psteps : List (PolyStep F)}
  (h_wf : TTGatesWellFormed P.I.spec.inputs.toFinset gates)
  (h_disj : Disjoint (ttGateOutputs gates) (P.I.Φpub.vars \ P.I.ioVars))
  (h_dom : varLits (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates) ⊆ P.litDomain)
  (h_p2_in : StepsIn P.litDomain psteps)
  (h_p2_deg : ∀ {s}, s ∈ psteps → s.resolvent.card + 1 ≤ P.degBound)
  (h_deg_dag : (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates).card + 1 ≤ P.degBound)
  (h_deg_iso : (ttGateOutputs gates).card + (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound)
  (h_deg_args : ∀ {g}, g ∈ gates → g.args.length + 1 ≤ P.degBound)
  (h_ref : PolyRefutation P.enc (P2Init P (ttTseitinGatesList gates)) psteps) :
  ∃ tr : ZKCECEnhancedTranscript F,
    tr.secClauses = ttTseitinGatesList gates ∧
    ∀ {χ : F}, ZKCECEnhancedVerify P tr χ := by
  obtain ⟨w2, hw2⟩ :=
    exists_p2Witness_of_polyRefutation h_p2_in h_p2_deg h_ref
  obtain ⟨w3, hw3⟩ :=
    exists_p3EnhancedWitness_of_wf h_wf h_disj h_dom h_deg_dag h_deg_iso h_deg_args
  refine ⟨⟨ttTseitinGatesList gates, w2, w3⟩, rfl, ?_⟩
  intro χ
  exact ⟨h_wf.ttTseitinGatesList_in_domain h_dom, hw2, hw3⟩

theorem zkcecEnhanced_complete_of_polyRefutation
  {P : Params F} {gates : List TTGate} {psteps : List (PolyStep F)}
  (h_wf : TTGatesWellFormed P.I.spec.inputs.toFinset gates)
  (h_disj : Disjoint (ttGateOutputs gates) (P.I.Φpub.vars \ P.I.ioVars))
  (h_dom : varLits (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates) ⊆ P.litDomain)
  (h_p2_in : StepsIn P.litDomain psteps)
  (h_p2_deg : ∀ {s}, s ∈ psteps → s.resolvent.card + 1 ≤ P.degBound)
  (h_deg_dag : (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates).card + 1 ≤ P.degBound)
  (h_deg_iso : (ttGateOutputs gates).card + (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound)
  (h_deg_args : ∀ {g}, g ∈ gates → g.args.length + 1 ≤ P.degBound)
  (h_ref : PolyRefutation P.enc (P2Init P (ttTseitinGatesList gates)) psteps) :
  ∃ tr : ZKCECEnhancedTranscript F,
    tr.secClauses = ttTseitinGatesList gates ∧
    prob (ZKCECEnhancedVerify P tr) = 1 := by
  obtain ⟨tr, h_eq, h_ver⟩ :=
    exists_zkcecEnhancedTranscript_of_polyRefutation
      h_wf h_disj h_dom h_p2_in h_p2_deg h_deg_dag h_deg_iso h_deg_args h_ref
  refine ⟨tr, h_eq, ?_⟩
  apply prob_of_forall
  intro χ
  exact h_ver

theorem zkcecEnhanced_complete
  {P : Params F} {gates : List TTGate} {steps : List Step}
  (h_wf : TTGatesWellFormed P.I.spec.inputs.toFinset gates)
  (h_disj : Disjoint (ttGateOutputs gates) (P.I.Φpub.vars \ P.I.ioVars))
  (h_dom : varLits (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates) ⊆ P.litDomain)
  (h_neg : ∀ {l}, l ∈ P.litDomain → l.neg ∈ P.litDomain)
  (h_ne : P.litDomain.Nonempty)
  (h_steps_dom : ∀ {s}, s ∈ steps → s.resolvent ⊆ P.litDomain)
  (h_steps_deg : ∀ {s}, s ∈ steps → s.resolvent.card + 1 ≤ P.degBound)
  (h_deg_dag : (P.I.spec.inputs.toFinset ∪ ttGateOutputs gates).card + 1 ≤ P.degBound)
  (h_deg_iso : (ttGateOutputs gates).card + (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound)
  (h_deg_args : ∀ {g}, g ∈ gates → g.args.length + 1 ≤ P.degBound)
  (h_ref : Refutation (P2Init P (ttTseitinGatesList gates)) steps) :
  ∃ tr : ZKCECEnhancedTranscript F,
    tr.secClauses = ttTseitinGatesList gates ∧
    prob (ZKCECEnhancedVerify P tr) = 1 := by
  obtain ⟨_, h_p2_in, h_p2_deg, h_pref⟩ :=
    exists_polyRefutation_in_domain (h_wf.ttTseitinGatesList_in_domain h_dom)
      h_neg h_ne h_steps_dom h_steps_deg h_ref
  exact zkcecEnhanced_complete_of_polyRefutation h_wf h_disj h_dom h_p2_in h_p2_deg
    h_deg_dag h_deg_iso h_deg_args h_pref

theorem checks_and_total_of_zkcecEnhanced_prob_gt
  {P : Params F} {tr : ZKCECEnhancedTranscript F}
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (ZKCECEnhancedVerify P tr)) :
  Blueprint.Checks P.I tr.secClauses.toFinset ∧
  Blueprint.Total P.I tr.secClauses.toFinset := by
  obtain ⟨_, h_dom, _⟩ := exists_of_prob_gt h_prob
  have h_unsat := unsat_of_p2_prob_gt h_dom (prob_gt_mono h_prob fun χ hχ => hχ.2.1)
  obtain ⟨h_total, h_iso⟩ :=
    total_and_isolated_of_p3Enhanced_prob_gt h_dom (prob_gt_mono h_prob fun χ hχ => hχ.2.2)
  exact ⟨⟨h_unsat, Blueprint.satisfiable_of_total h_total, h_iso⟩, h_total⟩

theorem zkcecEnhanced_sound_checks_and_total
  {P : Params F} {tr : ZKCECEnhancedTranscript F}
  (h_bad : ¬ (Blueprint.Checks P.I tr.secClauses.toFinset ∧
              Blueprint.Total P.I tr.secClauses.toFinset)) :
  prob (ZKCECEnhancedVerify P tr) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) :=
  le_of_not_gt fun h_prob => h_bad (checks_and_total_of_zkcecEnhanced_prob_gt h_prob)

theorem zkcecEnhanced_sound
  {P : Params F} {tr : ZKCECEnhancedTranscript F}
  (hI : P.I.WellFormed)
  (h_not_impl : ¬ Blueprint.Implements P.I tr.secClauses.toFinset) :
  prob (ZKCECEnhancedVerify P tr) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  apply zkcecEnhanced_sound_checks_and_total
  rintro ⟨h_checks, h_total⟩
  exact h_not_impl (Blueprint.sound_of_checks hI h_checks h_total)

theorem implements_of_zkcecEnhanced_prob_gt
  {P : Params F} {tr : ZKCECEnhancedTranscript F}
  (hI : P.I.WellFormed)
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (ZKCECEnhancedVerify P tr)) :
  Blueprint.Implements P.I tr.secClauses.toFinset := by
  by_contra h_not
  exact not_lt_of_ge (zkcecEnhanced_sound hI h_not) h_prob

theorem zkcecEnhanced_complete_circuit
  {P : Params F} {impl : Circuit} {steps : List Step}
  (h_wf : impl.WellFormed) (h_in : impl.inputs = P.I.spec.inputs)
  (h_iso : (tseitin impl).vars ∩ P.I.Φpub.vars ⊆ P.I.ioVars)
  (h_dom : varLits impl.wires ⊆ P.litDomain)
  (h_neg : ∀ {l}, l ∈ P.litDomain → l.neg ∈ P.litDomain)
  (h_ne : P.litDomain.Nonempty)
  (h_steps_dom : ∀ {s}, s ∈ steps → s.resolvent ⊆ P.litDomain)
  (h_steps_deg : ∀ {s}, s ∈ steps → s.resolvent.card + 1 ≤ P.degBound)
  (h_deg_dag : impl.wires.card + 1 ≤ P.degBound)
  (h_deg_iso : (impl.gates.map Prod.fst).toFinset.card +
    (P.I.Φpub.vars \ P.I.ioVars).card ≤ P.degBound)
  (h_ref : Refutation (P2Init P (ttTseitinGatesList (ttGates impl.gates))) steps) :
  ∃ tr : ZKCECEnhancedTranscript F,
    tr.secClauses = ttTseitinGatesList (ttGates impl.gates) ∧
    prob (ZKCECEnhancedVerify P tr) = 1 := by
  have h_outs := ttGateOutputs_ttGates (gl := impl.gates)
  have h_wires : P.I.spec.inputs.toFinset ∪ ttGateOutputs (ttGates impl.gates) = impl.wires := by
    rw [h_outs, ← h_in]
    rfl
  apply zkcecEnhanced_complete (steps := steps) ?_ ?_ ?_ h_neg h_ne h_steps_dom h_steps_deg
    ?_ ?_ ?_ h_ref
  · rw [← h_in]
    exact ttGatesWellFormed_ttGates.mpr h_wf.left
  · rw [h_outs, Finset.disjoint_left]
    intro v hv hv'
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨⟨v, g⟩, hvg, rfl⟩ := hv
    rw [Finset.mem_sdiff] at hv'
    exact hv'.right (h_iso (Finset.mem_inter.mpr ⟨out_mem_vars_tseitinGates hvg, hv'.left⟩))
  · rwa [h_wires]
  · rwa [h_wires]
  · rwa [h_outs]
  · intro g hg
    obtain ⟨v, g', hvg, rfl⟩ := mem_ttGates.mp hg
    rw [TTGate.args_ofGate]
    exact (Nat.succ_le_succ (h_wf.args_length_le hvg)).trans h_deg_dag

theorem equiv_of_zkcecEnhanced_prob_gt
  {P : Params F} {tr : ZKCECEnhancedTranscript F} {impl : Circuit}
  (hI : P.I.WellFormed) (h_wf : impl.WellFormed)
  (h_in : impl.inputs = P.I.spec.inputs) (h_out : impl.outputs = P.I.implOutputs)
  (h_eq : tr.secClauses.toFinset = ttTseitinGates (ttGates impl.gates))
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (ZKCECEnhancedVerify P tr)) :
  P.I.spec.Equiv impl := by
  have h_run : ∀ {ω}, CNF.Sat (impl.run ω) tr.secClauses.toFinset := by
    intro ω
    rw [h_eq, sat_ttTseitinGates_ttGates]
    exact h_wf.run_consistent
  intro ω
  exact Blueprint.equiv_of_implements hI h_wf h_in h_out h_run
    (implements_of_zkcecEnhanced_prob_gt hI h_prob)

theorem zkcecEnhanced_sound_circuit
  {P : Params F} {tr : ZKCECEnhancedTranscript F} {impl : Circuit}
  (hI : P.I.WellFormed) (h_wf : impl.WellFormed)
  (h_in : impl.inputs = P.I.spec.inputs) (h_out : impl.outputs = P.I.implOutputs)
  (h_eq : tr.secClauses.toFinset = ttTseitinGates (ttGates impl.gates))
  (h_not_equiv : ¬ P.I.spec.Equiv impl) :
  prob (ZKCECEnhancedVerify P tr) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) :=
  le_of_not_gt fun h_prob =>
    h_not_equiv (equiv_of_zkcecEnhanced_prob_gt hI h_wf h_in h_out h_eq h_prob)

/-- An equivalent implementation is always accepted for some concrete parameters, whose soundness
error can be made arbitrarily small. -/
theorem exists_params_zkcecEnhanced_complete {spec impl : Circuit} {ε : ℚ}
  (hC : Miter.Compatible spec impl) (h_equiv : spec.Equiv impl) (hε : 0 < ε) :
  ∃ (p : ℕ) (_ : Fact p.Prime) (P : Params (ZMod p)) (tr : ZKCECEnhancedTranscript (ZMod p)),
    P.I = Miter.Interface.ofCircuits spec impl ∧
    tr.secClauses = ttTseitinGatesList (ttGates impl.gates) ∧
    prob (ZKCECEnhancedVerify P tr) = 1 ∧
    (P.degBound : ℚ) / (Fintype.card (ZMod p) : ℚ) < ε := by
  set I := Miter.Interface.ofCircuits spec impl
  set secClauses := ttTseitinGatesList (ttGates impl.gates)
  have h_unsat : CNF.Unsatisfiable (I.Φpub.toList ++ secClauses).toFinset := by
    rw [CNF.unsat_iff]
    intro ω hω
    rw [List.toFinset_append, Finset.toList_toFinset, CNF.sat_union] at hω
    apply CNF.unsat_iff.mp (Miter.unsat_of_equiv hC h_equiv) (ω := ω)
    exact CNF.sat_union.mpr ⟨hω.left, sat_tseitin.mpr (sat_ttTseitinGates_ttGates.mp hω.right)⟩
  obtain ⟨steps, h_ref⟩ := exists_refutation_of_unsat h_unsat
  -- `0` only keeps the domain nonempty.
  let V : VarSet := insert 0
    (I.Φpub.vars ∪ impl.wires ∪ CNF.vars (steps.map Step.resolvent).toFinset)
  have h_pub : I.Φpub.vars ⊆ V := by
    intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_union]
    tauto
  have h_wires : impl.wires ⊆ V := by
    intro v hv
    simp only [V, Finset.mem_insert, Finset.mem_union]
    tauto
  have h_steps : ∀ {s}, s ∈ steps → s.resolvent ⊆ varLits V := by
    intro s hs
    apply clause_subset_varLits
    intro v hv
    have h_mem : s.resolvent ∈ (steps.map Step.resolvent).toFinset :=
      List.mem_toFinset.mpr (List.mem_map_of_mem hs)
    have := CNF.clause_vars_subset h_mem hv
    simp only [V, Finset.mem_insert, Finset.mem_union]
    tauto
  let d := 2 * V.card + 1
  obtain ⟨N, hN⟩ := exists_nat_gt ((d : ℚ) / ε)
  obtain ⟨p, h_le, hp⟩ := Nat.exists_infinite_primes (2 * freshVar V + N)
  have : Fact p.Prime := ⟨hp⟩
  have h_lt : ∀ v ∈ V, 2 * v + 1 < p := by
    intro v hv
    have h_double : ∀ {a b : ℕ}, a < b → 2 * a + 1 < 2 * b := by omega
    exact (h_double (lt_freshVar hv)).trans_le ((Nat.le_add_right _ N).trans h_le)
  let P := Params.ofVars I V d p h_pub h_lt
  have h_card_wires := Finset.card_le_card h_wires
  obtain ⟨tr, h_sec, h_prob⟩ := zkcecEnhanced_complete_circuit (P := P) (steps := steps)
    hC.impl_wellformed hC.inputs_eq.symm hC.isolated (varLits_mono h_wires) varLits_neg_mem
    ⟨⟨0, true⟩, mem_varLits.mpr (Finset.mem_insert_self ..)⟩ h_steps
    (fun hs => by
      have := Finset.card_le_card (h_steps hs)
      rw [card_varLits] at this
      exact Nat.succ_le_succ this)
    (by change _ ≤ 2 * V.card + 1; omega)
    (by
      have h_outs := Finset.card_le_card
        ((Finset.subset_union_right (s₁ := impl.inputs.toFinset)).trans h_wires)
      have h_aux := Finset.card_le_card ((Finset.sdiff_subset (t := I.ioVars)).trans h_pub)
      change _ + (I.Φpub.vars \ I.ioVars).card ≤ 2 * V.card + 1
      omega)
    h_ref
  refine ⟨p, inferInstance, P, tr, rfl, h_sec, h_prob, ?_⟩
  rw [ZMod.card]
  have h_p : (N : ℚ) ≤ p := by exact_mod_cast (Nat.le_add_left _ _).trans h_le
  have h_pos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  rw [div_lt_iff₀ h_pos]
  rw [div_lt_iff₀ hε] at hN
  change (d : ℚ) < ε * p
  nlinarith

end ZKCECEnhanced

end Protocol

end LeanZKCEC
