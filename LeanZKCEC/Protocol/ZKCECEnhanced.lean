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
  have h_sec_dom : ∀ {c}, c ∈ ttTseitinGatesList gates → c ⊆ P.litDomain := by
    intro c hc
    have hc_fin : c ∈ ttTseitinGates gates := List.mem_toFinset.mpr hc
    exact (clause_subset_varLits
      ((CNF.clause_vars_subset hc_fin).trans h_wf.vars_ttTseitinGates_subset)).trans h_dom
  obtain ⟨w2, hw2⟩ :=
    exists_p2Witness_of_polyRefutation h_p2_in h_p2_deg h_ref
  obtain ⟨w3, hw3⟩ :=
    exists_p3EnhancedWitness_of_wf h_wf h_disj h_dom h_deg_dag h_deg_iso h_deg_args
  refine ⟨⟨ttTseitinGatesList gates, w2, w3⟩, rfl, ?_⟩
  intro χ
  exact ⟨h_sec_dom, hw2, hw3⟩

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
  have h_sec_dom : ∀ {c}, c ∈ ttTseitinGatesList gates → c ⊆ P.litDomain := by
    intro c hc
    have hc_fin : c ∈ ttTseitinGates gates := List.mem_toFinset.mpr hc
    exact (clause_subset_varLits
      ((CNF.clause_vars_subset hc_fin).trans h_wf.vars_ttTseitinGates_subset)).trans h_dom
  obtain ⟨w2, hw2_prob⟩ :=
    p2_complete (P := P) (secClauses := ttTseitinGatesList gates)
      h_sec_dom h_neg h_ne h_steps_dom h_steps_deg h_ref
  obtain ⟨w3, hw3⟩ :=
    exists_p3EnhancedWitness_of_wf h_wf h_disj h_dom h_deg_dag h_deg_iso h_deg_args
  refine ⟨⟨ttTseitinGatesList gates, w2, w3⟩, rfl, ?_⟩
  have h_eq_pred :
      ZKCECEnhancedVerify P ⟨ttTseitinGatesList gates, w2, w3⟩ =
      P2Verify P (ttTseitinGatesList gates) w2 := by
    funext χ
    exact propext ⟨fun h => h.2.1, fun h2 => ⟨h_sec_dom, h2, hw3⟩⟩
  rw [h_eq_pred]
  exact hw2_prob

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

end ZKCECEnhanced

end Protocol

end LeanZKCEC
