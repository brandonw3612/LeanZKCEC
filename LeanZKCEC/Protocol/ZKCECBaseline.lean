import LeanZKCEC.Blueprint.Soundness
import LeanZKCEC.Protocol.P2
import LeanZKCEC.Protocol.P3Baseline
import LeanZKCEC.Protocol.P4

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

section ZKCECBaseline

variable {F : Type*} [Field F] [Fintype F]

structure ZKCECBaselineTranscript (F : Type*) [Semiring F] where
  secClauses : List Clause
  p2 : P2Witness F
  p3 : P3BaselineWitness F
  p4 : P4Witness F

def ZKCECBaselineVerify (P : Params F) (tr : ZKCECBaselineTranscript F) (χ : F) : Prop :=
  (∀ {c}, c ∈ tr.secClauses → c ⊆ P.litDomain) ∧
  P2Verify P tr.secClauses tr.p2 χ ∧
  P3BaselineVerify P tr.secClauses tr.p3 χ ∧
  P4Verify P tr.secClauses tr.p4 χ

theorem exists_zkcecBaselineTranscript_of_polyRefutation
  {P : Params F} {secClauses : List Clause} {psteps : List (PolyStep F)}
  (h_vars_dom : varLits (CNF.vars secClauses.toFinset) ⊆ P.litDomain)
  (h_p2_in : StepsIn P.litDomain psteps)
  (h_p2_deg : ∀ {s}, s ∈ psteps → s.resolvent.card + 1 ≤ P.degBound)
  (h_p3_deg : 2 * (CNF.vars secClauses.toFinset).card ≤ P.degBound)
  (h_p4_deg : ∀ {c}, c ∈ secClauses → c.card + P.forbidLits.card ≤ P.degBound)
  (h_ref : PolyRefutation P.enc (P2Init P secClauses) psteps)
  (h_sat : CNF.Satisfiable secClauses.toFinset)
  (h_iso : CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars) :
  ∃ tr : ZKCECBaselineTranscript F,
    tr.secClauses = secClauses ∧ ∀ {χ : F}, ZKCECBaselineVerify P tr χ := by
  have h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain := by
    intro c hc
    exact (clause_subset_varLits (CNF.clause_vars_subset (List.mem_toFinset.mpr hc))).trans
      h_vars_dom
  obtain ⟨w2, hw2⟩ := exists_p2Witness_of_polyRefutation h_p2_in h_p2_deg h_ref
  obtain ⟨w3, hw3⟩ := exists_p3BaselineWitness_of_sat P secClauses h_vars_dom h_p3_deg h_sat
  obtain ⟨w4, hw4⟩ := exists_p4Witness_of_isolated P secClauses h_dom h_p4_deg h_iso
  refine ⟨⟨secClauses, w2, w3, w4⟩, rfl, ?_⟩
  intro χ
  exact ⟨h_dom, hw2, hw3, hw4⟩

theorem zkcecBaseline_complete_of_polyRefutation
  {P : Params F} {secClauses : List Clause} {psteps : List (PolyStep F)}
  (h_vars_dom : varLits (CNF.vars secClauses.toFinset) ⊆ P.litDomain)
  (h_p2_in : StepsIn P.litDomain psteps)
  (h_p2_deg : ∀ {s}, s ∈ psteps → s.resolvent.card + 1 ≤ P.degBound)
  (h_p3_deg : 2 * (CNF.vars secClauses.toFinset).card ≤ P.degBound)
  (h_p4_deg : ∀ {c}, c ∈ secClauses → c.card + P.forbidLits.card ≤ P.degBound)
  (h_ref : PolyRefutation P.enc (P2Init P secClauses) psteps)
  (h_sat : CNF.Satisfiable secClauses.toFinset)
  (h_iso : CNF.vars secClauses.toFinset ∩ P.I.Φpub.vars ⊆ P.I.ioVars) :
  ∃ tr : ZKCECBaselineTranscript F,
    tr.secClauses = secClauses ∧ prob (ZKCECBaselineVerify P tr) = 1 := by
  obtain ⟨tr, h_eq, h_ver⟩ := exists_zkcecBaselineTranscript_of_polyRefutation
      h_vars_dom h_p2_in h_p2_deg h_p3_deg h_p4_deg h_ref h_sat h_iso
  refine ⟨tr, h_eq, ?_⟩
  apply prob_of_forall
  intro χ
  exact h_ver

theorem zkcecBaseline_complete
  {P : Params F} {secClauses : List Clause} {steps : List Step}
  (h_vars_dom : varLits (CNF.vars secClauses.toFinset) ⊆ P.litDomain)
  (h_neg : ∀ {l}, l ∈ P.litDomain → l.neg ∈ P.litDomain)
  (h_ne : P.litDomain.Nonempty)
  (h_steps_dom : ∀ {s}, s ∈ steps → s.resolvent ⊆ P.litDomain)
  (h_steps_deg : ∀ {s}, s ∈ steps → s.resolvent.card + 1 ≤ P.degBound)
  (h_p3_deg : 2 * (CNF.vars secClauses.toFinset).card ≤ P.degBound)
  (h_p4_deg : ∀ {c}, c ∈ secClauses → c.card + P.forbidLits.card ≤ P.degBound)
  (h_ref : Refutation (P2Init P secClauses) steps)
  (h_checks : Blueprint.Checks P.I secClauses.toFinset) :
  ∃ tr : ZKCECBaselineTranscript F,
    tr.secClauses = secClauses ∧ prob (ZKCECBaselineVerify P tr) = 1 := by
  have h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain := by
    intro c hc
    exact (clause_subset_varLits (CNF.clause_vars_subset (List.mem_toFinset.mpr hc))).trans
      h_vars_dom
  obtain ⟨w2, hw2_prob⟩ := p2_complete h_dom h_neg h_ne h_steps_dom h_steps_deg h_ref
  obtain ⟨w3, hw3⟩ := exists_p3BaselineWitness_of_sat P secClauses h_vars_dom h_p3_deg h_checks.sat
  obtain ⟨w4, hw4⟩ := exists_p4Witness_of_isolated P secClauses h_dom h_p4_deg h_checks.isolated
  refine ⟨⟨secClauses, w2, w3, w4⟩, rfl, ?_⟩
  have h_eq_pred :
      ZKCECBaselineVerify P ⟨secClauses, w2, w3, w4⟩ = P2Verify P secClauses w2 := by
    funext χ
    apply propext
    constructor
    · intro h
      exact h.right.left
    · intro h
      exact ⟨h_dom, h, hw3, hw4⟩
  rw [h_eq_pred]
  exact hw2_prob

theorem checks_of_zkcecBaseline_prob_gt
  {P : Params F} {tr : ZKCECBaselineTranscript F}
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (ZKCECBaselineVerify P tr)) :
  Blueprint.Checks P.I tr.secClauses.toFinset := by
  obtain ⟨_, h_dom, _⟩ := exists_of_prob_gt h_prob
  constructor
  · exact unsat_of_p2_prob_gt h_dom (prob_gt_mono h_prob fun χ hχ => hχ.2.1)
  · exact satisfiable_of_p3Baseline_prob_gt h_dom (prob_gt_mono h_prob fun χ hχ => hχ.2.2.1)
  · exact isolated_of_p4_prob_gt (prob_gt_mono h_prob fun χ hχ => hχ.2.2.2)

theorem zkcecBaseline_sound_checks
  {P : Params F} {tr : ZKCECBaselineTranscript F}
  (h_not_checks : ¬ Blueprint.Checks P.I tr.secClauses.toFinset) :
  prob (ZKCECBaselineVerify P tr) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) :=
  le_of_not_gt fun h_prob => h_not_checks (checks_of_zkcecBaseline_prob_gt h_prob)

theorem zkcecBaseline_partial_sound
  {P : Params F} {tr : ZKCECBaselineTranscript F} {ω : Assignment}
  (hI : P.I.WellFormed)
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (ZKCECBaselineVerify P tr))
  (hω : CNF.Sat ω tr.secClauses.toFinset) :
  P.I.implOutputs.map ω = P.I.spec.eval ω := by
  have h_checks := checks_of_zkcecBaseline_prob_gt h_prob
  exact Blueprint.partial_sound hI h_checks.unsat h_checks.isolated hω

theorem zkcecBaseline_sound_of_total
  {P : Params F} {tr : ZKCECBaselineTranscript F}
  (hI : P.I.WellFormed)
  (h_total : Blueprint.Total P.I tr.secClauses.toFinset)
  (h_not_impl : ¬ Blueprint.Implements P.I tr.secClauses.toFinset) :
  prob (ZKCECBaselineVerify P tr) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  apply zkcecBaseline_sound_checks
  intro h_checks
  exact h_not_impl (Blueprint.sound_of_checks hI h_checks h_total)

theorem zkcecBaseline_sound_tseitin
  {P : Params F} {tr : ZKCECBaselineTranscript F} {impl : Circuit}
  (hI : P.I.WellFormed) (h_wf : impl.WellFormed)
  (h_in : impl.inputs = P.I.spec.inputs) (h_out : impl.outputs = P.I.implOutputs)
  (h_eq : tr.secClauses.toFinset = tseitin impl)
  (h_not_equiv : ¬ P.I.spec.Equiv impl) :
  prob (ZKCECBaselineVerify P tr) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  apply zkcecBaseline_sound_checks
  intro h_checks
  rw [h_eq] at h_checks
  exact h_not_equiv (Blueprint.sound_tseitin hI h_wf h_in h_out h_checks.unsat h_checks.isolated)

end ZKCECBaseline

end Protocol

end LeanZKCEC
