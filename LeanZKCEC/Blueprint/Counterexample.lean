import LeanZKCEC.Blueprint.Soundness

namespace LeanZKCEC

namespace Blueprint

namespace Counterexample

-- x2 = x0 ∧ x1
def spec : Circuit := {
  inputs := [0, 1],
  outputs := [2],
  gates := [(2, .and 0 1)]
}

-- x3 = x1 ∧ x1 = x1
def impl : Circuit := {
  inputs := [0, 1],
  outputs := [3],
  gates := [(3, .and 1 1)]
}

def I : Miter.Interface := Miter.Interface.ofCircuits spec impl

def Φsec : CNF := tseitin impl ∪ {{⟨0, true⟩}}

theorem spec_wellformed : spec.WellFormed := by
  simp [Circuit.WellFormed, spec, GatesWellFormed, Gate.args, Circuit.IsWire]

theorem impl_wellformed : impl.WellFormed := by
  simp [Circuit.WellFormed, impl, GatesWellFormed, Gate.args, Circuit.IsWire]

theorem I_wellformed : I.WellFormed where
  spec_wellformed := spec_wellformed
  outputs_len := rfl
  outputs_fresh := by
    simp [I, impl, spec, Circuit.IsWire]

theorem not_equiv : ¬ spec.Equiv impl := by
  simp [Circuit.Equiv, spec, impl, Circuit.eval, Circuit.run, runGates, Gate.eval]
  let ω : Assignment := fun v => decide (v = 1)
  exact ⟨ω, by simp [ω]⟩

theorem sat_Φsec_x0 {ω : Assignment} (hω : Φsec.Sat ω) : ω 0 = true := by
  simp [CNF.Sat, Φsec, tseitin, Literal.eval, impl, tseitinGates, Clause.Sat, Tseitin.gateClauses] at hω
  simp [hω]

theorem Φsec_unsat : (I.Φpub ∪ Φsec).Unsatisfiable := by
  simp [CNF.Unsatisfiable, CNF.Satisfiable, CNF.Sat,
        I, spec, impl, Miter.Interface.ofCircuits,
        Miter.Interface.Φpub, Miter.Interface.outClause,
        Miter.Interface.base, Miter.Interface.knownVars,
        Miter.Interface.Φio, Miter.Interface.ioGates,
        Clause.Sat, Literal.eval,
        outLiterals, Circuit.wires,
        tseitin, tseitinGates, Tseitin.gateClauses, diffGates, freshVar,
        Φsec]
  aesop

theorem Φsec_sat : Φsec.Satisfiable := by
  simp [CNF.Satisfiable, CNF.Sat, Φsec, Literal.eval,
        tseitin, tseitinGates, Tseitin.gateClauses, impl,
        Clause.Sat]
  use fun _ => true
  simp

theorem Φsec_isolated : Φsec.vars ∩ I.Φpub.vars ⊆ I.ioVars := by
  intro v hv
  simp [Φsec, tseitin, tseitinGates, Tseitin.gateClauses, impl] at hv
  simp [I, Miter.Interface.ioVars, spec, impl]
  tauto

theorem Φsec_checks : Checks I Φsec where
  unsat := Φsec_unsat
  sat := Φsec_sat
  isolated := Φsec_isolated

theorem honest_isolated : (tseitin impl).vars ∩ I.Φpub.vars ⊆ I.ioVars := by
  intro v hv
  simp [tseitin, tseitinGates, Tseitin.gateClauses, impl] at hv
  simp [I, Miter.Interface.ioVars, spec, impl]
  tauto

theorem honest_sat : (I.Φpub ∪ tseitin impl).Satisfiable := by
  simp [CNF.Satisfiable, CNF.Sat,
        I, spec, impl, Miter.Interface.ofCircuits,
        Miter.Interface.Φpub, Miter.Interface.outClause,
        Miter.Interface.base, Miter.Interface.knownVars,
        Miter.Interface.Φio, Miter.Interface.ioGates,
        Clause.Sat, Literal.eval,
        outLiterals, Circuit.wires,
        tseitin, tseitinGates, Tseitin.gateClauses, diffGates, freshVar]
  use fun v => decide (v = 1 ∨ v = 3 ∨ v = 4)
  simp

theorem Φsec_not_total : ¬ Total I Φsec := by
  simp [Total, CNF.ProjSat, CNF.Sat, Clause.Sat, Literal.eval, Set.EqOn,
        I, spec, impl, Φsec, tseitin, tseitinGates, Tseitin.gateClauses]
  use fun v => decide (v = 1)
  simp
  aesop

theorem Φimpl_total : Total I (tseitin impl) :=
  total_tseitin impl_wellformed rfl

theorem Φsec_not_implements : ¬ Implements I Φsec := by
  simp [Implements, CNF.ProjSat, CNF.Sat, Clause.Sat, Literal.eval, Set.EqOn,
        I, Miter.Interface.ioVars, spec, impl, Circuit.eval, Circuit.run, runGates, Gate.eval,
        Φsec, tseitin, tseitinGates, Tseitin.gateClauses]
  use fun v => decide (v = 1)
  simp
  aesop

theorem checks_not_sufficient :
  ∃ I Φsec, I.WellFormed ∧ Checks I Φsec ∧ ¬ Implements I Φsec :=
  ⟨I, Φsec, I_wellformed, Φsec_checks, Φsec_not_implements⟩

end Counterexample

end Blueprint

end LeanZKCEC
