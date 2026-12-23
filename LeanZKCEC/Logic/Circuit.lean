import LeanZKCEC.Logic.TruthTable

namespace LeanZKCEC

inductive Gate where
  | not (a : Variable)
  | and (a b : Variable)
  | or (a b : Variable)
  | xor (a b : Variable)
deriving DecidableEq, Repr

abbrev GateList := List (Variable × Gate)

namespace Gate

def args : Gate → VarList
  | not a => [a]
  | and a b => [a, b]
  | or a b => [a, b]
  | xor a b => [a, b]

def eval (ω : Assignment) : Gate → Bool
  | not a => !ω a
  | and a b => ω a && ω b
  | or a b => ω a || ω b
  | xor a b => ω a ^^ ω b

theorem eval_congr {σ τ : Assignment} {g : Gate}
  (h : ∀ {a}, a ∈ g.args → σ a = τ a) :
  g.eval σ = g.eval τ := by
  cases g <;> simp_all [args, eval]

end Gate

namespace TTGate

def ofGate (v : Variable) : Gate → TTGate
  | .not a => ⟨v, [a], fun bs => match bs with | [x] => !x | _ => false⟩
  | .and a b => ⟨v, [a, b], fun bs => match bs with | [x, y] => x && y | _ => false⟩
  | .or a b => ⟨v, [a, b], fun bs => match bs with | [x, y] => x || y | _ => false⟩
  | .xor a b => ⟨v, [a, b], fun bs => match bs with | [x, y] => x ^^ y | _ => false⟩

@[simp]
theorem out_ofGate {v : Variable} {g : Gate} :
  (ofGate v g).out = v := by
  cases g <;> rfl

theorem eval_ofGate {ω : Assignment} {v : Variable} {g : Gate} :
  (ofGate v g).eval ω = g.eval ω := by
  cases g <;> rfl

theorem args_ofGate {v : Variable} {g : Gate} :
  (ofGate v g).args = g.args := by
  cases g <;> rfl

end TTGate

def runGates : GateList → Assignment → Assignment
  | [], ω => ω
  | (v, g) :: rest, ω => runGates rest (Function.update ω v (g.eval ω))

def GatesWellFormed : VarSet → GateList → Prop
  | _, [] => True
  | V, (v, g) :: rest =>
    (∀ {a}, a ∈ g.args → a ∈ V) ∧ v ∉ V ∧ GatesWellFormed (insert v V) rest

def GatesConsistent (ω : Assignment) (gl : GateList) : Prop :=
  ∀ {v g}, ⟨v, g⟩ ∈ gl → ω v = g.eval ω

theorem GatesConsistent.cons {ω : Assignment} {gl : GateList}
  {v : Variable} {g : Gate} :
    GatesConsistent ω (⟨v, g⟩ :: gl) ↔
    ω v = g.eval ω ∧ GatesConsistent ω gl := by
  unfold GatesConsistent
  simp [List.mem_cons, or_imp, forall_and]

/-! A netlist is a list of truth-table gates, so its metatheory is inherited from `TTGate`. -/

def ttGates (gl : GateList) : List TTGate :=
  gl.map fun p => TTGate.ofGate p.1 p.2

theorem ofGate_mem_ttGates {gl : GateList} {v : Variable} {g : Gate}
  (h : ⟨v, g⟩ ∈ gl) :
  TTGate.ofGate v g ∈ ttGates gl :=
  List.mem_map_of_mem (f := fun p => TTGate.ofGate p.1 p.2) h

theorem mem_ttGates {gl : GateList} {g : TTGate} :
  g ∈ ttGates gl ↔ ∃ v' g', ⟨v', g'⟩ ∈ gl ∧ TTGate.ofGate v' g' = g := by
  simp [ttGates]

theorem runTTGates_ttGates :
  ∀ {gl : GateList} {ω : Assignment}, runTTGates (ttGates gl) ω = runGates gl ω
  | [], _ => rfl
  | (v, g) :: rest, ω => by
    simpa [ttGates, runTTGates, runGates, TTGate.eval_ofGate] using
      runTTGates_ttGates (gl := rest)

theorem ttGatesWellFormed_ttGates :
  ∀ {gl : GateList} {V : VarSet}, TTGatesWellFormed V (ttGates gl) ↔ GatesWellFormed V gl
  | [], _ => Iff.rfl
  | (v, g) :: rest, V => by
    simpa [ttGates, TTGatesWellFormed, GatesWellFormed, TTGate.args_ofGate] using
      fun _ _ => ttGatesWellFormed_ttGates (gl := rest)

theorem ttGatesConsistent_ttGates {ω : Assignment} {gl : GateList} :
  TTGatesConsistent ω (ttGates gl) ↔ GatesConsistent ω gl := by
  constructor
  · intro h v g hvg
    simpa [TTGate.eval_ofGate] using h (ofGate_mem_ttGates hvg)
  · intro h g hg
    obtain ⟨v', g', hvg', rfl⟩ := mem_ttGates.mp hg
    simpa [TTGate.eval_ofGate] using h hvg'

theorem ttGateOutputs_ttGates {gl : GateList} :
  ttGateOutputs (ttGates gl) = (gl.map Prod.fst).toFinset := by
  simp [ttGateOutputs, ttGates, Function.comp_def]

theorem runGates_frame {v : Variable} :
  ∀ {gl : GateList} {ω : Assignment},
    (∀ {v' g'}, ⟨v', g'⟩ ∈ gl → v' ≠ v) → runGates gl ω v = ω v := by
  intro gl ω h
  rw [← runTTGates_ttGates]
  apply runTTGates_frame
  intro g hg
  obtain ⟨v', g', hvg', rfl⟩ := mem_ttGates.mp hg
  simpa using h hvg'

theorem GatesWellFormed.arg_mem : ∀ {gl : GateList} {V : VarSet},
  GatesWellFormed V gl →
    ∀ {v g}, (v, g) ∈ gl →
      ∀ {a}, a ∈ g.args → a ∈ V ∨
                          ∃ v' g', (v', g') ∈ gl ∧ v' = a := by
  intro gl V h_wf v g hvg a ha
  rw [← TTGate.args_ofGate (v := v)] at ha
  have h := (ttGatesWellFormed_ttGates.mpr h_wf).arg_mem (ofGate_mem_ttGates hvg) ha
  simpa [ttGateOutputs, ttGates] using h

theorem GatesWellFormed.out_not_mem :
  ∀ {gl : GateList} {V : VarSet},
    GatesWellFormed V gl → ∀ {v g}, ⟨v, g⟩ ∈ gl → v ∉ V := by
  intro gl V h_wf v g hvg
  simpa using (ttGatesWellFormed_ttGates.mpr h_wf).out_not_mem (ofGate_mem_ttGates hvg)

theorem GatesWellFormed.out_not_mem_args :
  ∀ {gl : GateList} {V : VarSet},
    GatesWellFormed V gl → ∀ {v g}, ⟨v, g⟩ ∈ gl → v ∉ g.args
  | [], _, _, _, _, hvg => by simp at hvg
  | (_, _) :: rest, V, ⟨h_args, h_out, h_rest⟩, v, g, hvg => by
    rw [List.mem_cons] at hvg
    rcases hvg with h_eq | hvg
    · cases h_eq
      exact fun h => h_out (h_args h)
    · exact out_not_mem_args h_rest hvg

theorem GatesWellFormed.runGates_consistent :
  ∀ {gl : GateList} {V : VarSet} {ω : Assignment},
    GatesWellFormed V gl → GatesConsistent (runGates gl ω) gl := by
  intro gl V ω h_wf
  rw [← ttGatesConsistent_ttGates, ← runTTGates_ttGates]
  exact (ttGatesWellFormed_ttGates.mpr h_wf).runTTGates_consistent

theorem GatesWellFormed.consistent_unique :
  ∀ {gl : GateList} {V : VarSet} {σ τ : Assignment},
    GatesWellFormed V gl → GatesConsistent σ gl → GatesConsistent τ gl →
    (∀ {v}, v ∈ V → σ v = τ v) → ∀ {v g}, ⟨v, g⟩ ∈ gl → σ v = τ v := by
  intro gl V σ τ h_wf hσ hτ h_eq v g hvg
  simpa using (ttGatesWellFormed_ttGates.mpr h_wf).consistent_unique
    (ttGatesConsistent_ttGates.mpr hσ) (ttGatesConsistent_ttGates.mpr hτ) h_eq
    (ofGate_mem_ttGates hvg)

structure Circuit where
  inputs : VarList
  gates : GateList
  outputs : VarList
deriving Repr

namespace Circuit

def run (C : Circuit) (ω : Assignment) : Assignment :=
  runGates C.gates ω

def eval (C : Circuit) (ω : Assignment) : List Bool :=
  C.outputs.map (C.run ω)

def IsWire (C : Circuit) (v : Variable) : Prop :=
  v ∈ C.inputs ∨ ∃ v' g', ⟨v', g'⟩ ∈ C.gates ∧ v' = v

def wires (C : Circuit) : VarSet :=
  C.inputs.toFinset ∪ (C.gates.map Prod.fst).toFinset

def ioVars (C : Circuit) : VarSet :=
  C.inputs.toFinset ∪ C.outputs.toFinset

@[simp]
theorem mem_wires {C : Circuit} {v : Variable} :
  v ∈ C.wires ↔ C.IsWire v := by
  simp [wires, IsWire]

def WellFormed (C : Circuit) : Prop :=
  GatesWellFormed C.inputs.toFinset C.gates ∧
  ∀ {v}, v ∈ C.outputs → C.IsWire v

def Consistent (C : Circuit) (ω : Assignment) : Prop :=
  GatesConsistent ω C.gates

def Equiv (C C' : Circuit) : Prop :=
  ∀ {ω}, C.eval ω = C'.eval ω

theorem Equiv.refl (C : Circuit) : C.Equiv C := by
  simp_all [Equiv]

theorem Equiv.symm {C C' : Circuit} : C.Equiv C' → C'.Equiv C := by
  simp_all [Equiv]

theorem Equiv.trans {C C' C'' : Circuit} :
  C.Equiv C' → C'.Equiv C'' → C.Equiv C'' := by
  simp_all [Equiv]

theorem WellFormed.args_length_le {C : Circuit} {v : Variable} {g : Gate}
  (hC : C.WellFormed) (hvg : ⟨v, g⟩ ∈ C.gates) :
  g.args.length ≤ C.wires.card := by
  have h_arg : ∀ {a}, a ∈ g.args → 2 ≤ C.wires.card := by
    intro a ha
    have h_ne : a ≠ v := by
      rintro rfl
      exact hC.left.out_not_mem_args hvg ha
    rw [← Finset.card_pair h_ne]
    apply Finset.card_le_card
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, mem_wires]
    refine ⟨?_, Or.inr ⟨v, g, hvg, rfl⟩⟩
    simpa [IsWire] using hC.left.arg_mem hvg ha
  cases g with
  | not a => exact (Nat.le_succ 1).trans (h_arg (List.mem_singleton_self a))
  | and a b => exact h_arg (a := a) (by simp [Gate.args])
  | or a b => exact h_arg (a := a) (by simp [Gate.args])
  | xor a b => exact h_arg (a := a) (by simp [Gate.args])

theorem WellFormed.run_input {C : Circuit} {v : Variable} {ω : Assignment}
  (hC : C.WellFormed) (hv : v ∈ C.inputs) :
  C.run ω v = ω v := by
  unfold run
  unfold WellFormed at hC
  obtain ⟨h_gwf, h_out⟩ := hC
  apply runGates_frame
  intro v g hvg h_eq
  apply h_gwf.out_not_mem hvg
  simp_all

theorem WellFormed.run_consistent {C : Circuit} {ω : Assignment}
  (hC : C.WellFormed) :
  C.Consistent (C.run ω) := by
  unfold Consistent run
  unfold WellFormed at hC
  obtain ⟨h_gwf, h_out⟩ := hC
  exact h_gwf.runGates_consistent

theorem WellFormed.total {C : Circuit} (τ : Assignment)
  (hC : C.WellFormed) :
  ∃ σ, C.Consistent σ ∧
       ∀ {v}, v ∈ C.inputs → σ v = τ v := by
  refine ⟨C.run τ, ⟨hC.run_consistent, ?_⟩⟩
  intro v hv
  exact hC.run_input hv

theorem WellFormed.consistent_eq_run
  {C : Circuit} {ω : Assignment} {v : Variable}
  (hC : C.WellFormed) (hω : C.Consistent ω) (hv : C.IsWire v) :
  C.run ω v = ω v := by
  rcases hv with hv | ⟨v, g, hvg, rfl⟩
  · exact hC.run_input hv
  · have ⟨h_gwf, h_out⟩ := hC
    have h_run : GatesConsistent (C.run ω) C.gates :=
      GatesWellFormed.runGates_consistent h_gwf
    apply h_gwf.consistent_unique h_run hω ?_ hvg
    intro v hv
    apply hC.run_input
    simp_all

theorem WellFormed.outputs_of_consistent {C : Circuit} {ω : Assignment}
  (hC : C.WellFormed) (hω : C.Consistent ω) :
  C.outputs.map ω = C.eval ω := by
  unfold eval
  rw [List.map_inj_left]
  intro v hv
  rw [hC.consistent_eq_run hω (hC.right hv)]

theorem WellFormed.run_congr {C : Circuit} {σ τ : Assignment} {v : Variable}
  (hC : C.WellFormed) (h_eq : ∀ {v}, v ∈ C.inputs → σ v = τ v)
  (hv : C.IsWire v) :
  C.run σ v = C.run τ v := by
  rcases hv with hv | ⟨v, g, hvg, rfl⟩
  · simp [hC.run_input hv]
    exact h_eq hv
  · have ⟨h_gwf, h_out⟩ := hC
    apply h_gwf.consistent_unique (hC.run_consistent) (hC.run_consistent) ?_ hvg
    intro v hv
    simp_all [hC.run_input]

theorem WellFormed.eval_congr {C : Circuit} {σ τ : Assignment}
  (hC : C.WellFormed) (h_eq : ∀ {v}, v ∈ C.inputs → σ v = τ v) :
  C.eval σ = C.eval τ := by
  unfold Circuit.eval
  rw [List.map_inj_left]
  intro v hv
  have ⟨h_gwf, h_out⟩ := hC
  exact hC.run_congr h_eq (h_out hv)

end Circuit

end LeanZKCEC
