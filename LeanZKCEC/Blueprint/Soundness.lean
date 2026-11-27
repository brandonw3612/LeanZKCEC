import LeanZKCEC.Logic.Miter
import LeanZKCEC.Blueprint.Projection

namespace LeanZKCEC

namespace Blueprint

theorem projSat_mono {Φ : CNF} {ω : Assignment} {S T : VarSet}
  (h : S ⊆ T) (hT : Φ.ProjSat ω T) :
  Φ.ProjSat ω S := by
  obtain ⟨ω', hω', h_eq⟩ := hT
  refine ⟨ω', hω', ?_⟩
  apply h_eq.mono
  simp [h]

theorem general_sound {Φsys Φprop : CNF} {VIO : VarSet} {ω : Assignment}
  (h_vars : Φsys.vars ∩ Φprop.vars ⊆ VIO)
  (h_unsat : (Φsys ∪ Φprop).Unsatisfiable) (hω : Φsys.Sat ω) :
  ¬ Φprop.ProjSat ω VIO := by
  intro h_proj
  apply CNF.disjoint_projections h_unsat
  constructor
  · exact CNF.projSat_of_sat hω
  · exact projSat_mono h_vars h_proj

structure Checks (I : Miter.Interface) (Φsec : CNF) : Prop where
  unsat : (I.Φpub ∪ Φsec).Unsatisfiable
  sat : Φsec.Satisfiable
  isolated : Φsec.vars ∩ I.Φpub.vars ⊆ I.ioVars

def Total (I : Miter.Interface) (Φsec : CNF) : Prop :=
  ∀ {ω}, Φsec.ProjSat ω I.spec.inputs.toFinset

def Implements (I : Miter.Interface) (Φsec : CNF) : Prop :=
  ∀ {ω}, Φsec.ProjSat ω I.ioVars ↔ I.implOutputs.map ω = I.spec.eval ω

variable {I : Miter.Interface} {Φsec : CNF}

theorem partial_sound {ω : Assignment}
  (hI : I.WellFormed) (h_P2 : (I.Φpub ∪ Φsec).Unsatisfiable)
  (h_P4 : Φsec.vars ∩ I.Φpub.vars ⊆ I.ioVars) (hω : Φsec.Sat ω) :
  I.implOutputs.map ω = I.spec.eval ω :=
  Miter.Interface.outputs_of_unsat hI h_P4 hω h_P2

theorem satisfiable_of_total (h_total : Total I Φsec) :
  Φsec.Satisfiable := by
  unfold Total at h_total
  let ff : Assignment := Function.const Variable false
  obtain ⟨ω, hω, h_eq⟩ := h_total (ω := ff)
  exact ⟨ω, hω⟩

theorem sound (hI : I.WellFormed) (h_P2 : (I.Φpub ∪ Φsec).Unsatisfiable)
  (h_P4 : Φsec.vars ∩ I.Φpub.vars ⊆ I.ioVars) (h_total : Total I Φsec) :
  Implements I Φsec := by
  unfold Total at h_total
  unfold Implements
  intro ω
  constructor
  · rintro ⟨ω', hω', h_eq⟩
    have h_out := partial_sound hI h_P2 h_P4 hω'
    have h_in : ∀ {v}, v ∈ I.spec.inputs → ω' v = ω v := by
      intro v hv
      apply h_eq
      simp [Miter.Interface.ioVars, hv]
    have h_impl : ∀ {v}, v ∈ I.implOutputs → ω' v = ω v := by
      intro v hv
      apply h_eq
      simp [Miter.Interface.ioVars, hv]
    rw [← List.map_inj_left] at h_impl
    rw [← h_impl, h_out]
    exact hI.spec_wellformed.eval_congr h_in
  · intro h_out
    obtain ⟨ω', hω', h_eq⟩ := h_total (ω := ω)
    have h_in : ∀ {v}, v ∈ I.spec.inputs → ω' v = ω v := by
      intro v hv
      apply h_eq
      simp [hv]
    have h_map : I.implOutputs.map ω' = I.implOutputs.map ω := by
      rw [partial_sound hI h_P2 h_P4 hω', h_out]
      exact hI.spec_wellformed.eval_congr h_in
    refine ⟨ω', hω', ?_⟩
    intro v hv
    simp [Miter.Interface.ioVars] at hv
    rcases hv with hv | hv
    · exact h_in hv
    · rw [List.map_inj_left] at h_map
      exact h_map v hv

theorem sound_of_checks (hI : I.WellFormed) (h_checks : Checks I Φsec)
  (h_total : Total I Φsec) :
  Implements I Φsec :=
  sound hI h_checks.unsat h_checks.isolated h_total

theorem unsat_of_implements (hI : I.WellFormed) (h_impl : Implements I Φsec) :
  (I.Φpub ∪ Φsec).Unsatisfiable := by
  unfold Implements at h_impl
  apply Miter.Interface.unsat_of_outputs hI
  intro ω hω
  apply CNF.projSat_of_sat (S := I.ioVars) at hω
  simp [← h_impl, hω]

theorem unsat_iff_implements (hI : I.WellFormed)
  (h_P4 : Φsec.vars ∩ I.Φpub.vars ⊆ I.ioVars)
  (h_total : Total I Φsec) :
  (I.Φpub ∪ Φsec).Unsatisfiable ↔ Implements I Φsec := by
  constructor
  · intro h_P2
    exact sound hI h_P2 h_P4 h_total
  · intro h_impl
    exact unsat_of_implements hI h_impl

theorem total_tseitin {impl : Circuit}
  (h_wf : impl.WellFormed) (h_in : impl.inputs = I.spec.inputs) :
  Total I (tseitin impl) := by
  unfold Total
  intro ω
  rw [← h_in]
  exact tseitin_total h_wf

theorem sound_tseitin {impl : Circuit}
  (hI : I.WellFormed) (h_wf : impl.WellFormed)
  (h_in : impl.inputs = I.spec.inputs) (h_out : impl.outputs = I.implOutputs)
  (h_P2 : (I.Φpub ∪ tseitin impl).Unsatisfiable)
  (h_P4 : (tseitin impl).vars ∩ I.Φpub.vars ⊆ I.ioVars) :
  I.spec.Equiv impl := by
  have h_total : Total I (tseitin impl) := total_tseitin h_wf h_in
  have h_impl : Implements I (tseitin impl) := sound hI h_P2 h_P4 h_total
  unfold Implements at h_impl
  unfold Circuit.Equiv
  intro ω
  have hω : (tseitin impl).Sat (impl.run ω) := by
    rw [sat_tseitin]
    exact h_wf.run_consistent
  have hω_out : List.map (impl.run ω) impl.outputs =
                I.spec.eval (impl.run ω) := by
    rw [h_out, ← h_impl (ω := impl.run ω)]
    exact CNF.projSat_of_sat hω
  have h_spec_in : ∀ {v}, v ∈ I.spec.inputs → impl.run ω v = ω v := by
    intro v hv
    rw [← h_in] at hv
    exact h_wf.run_input hv
  rw [← hI.spec_wellformed.eval_congr h_spec_in,
      ← hω_out]
  rfl

theorem checks_tseitin {spec impl : Circuit}
  (hC : Miter.Compatible spec impl) (h_eq : spec.Equiv impl) :
  Checks (Miter.Interface.ofCircuits spec impl) (tseitin impl) where
  unsat := Miter.unsat_of_equiv hC h_eq
  sat := tseitin_satisfiable hC.impl_wellformed
  isolated := hC.isolated

end Blueprint

end LeanZKCEC
