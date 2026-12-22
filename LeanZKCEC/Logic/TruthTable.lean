import LeanZKCEC.Logic.Vars

namespace LeanZKCEC

structure TTGate where
  out : Variable
  args : VarList
  tt : List Bool → Bool

namespace TTGate

def eval (ω : Assignment) (g : TTGate) : Bool :=
  g.tt (g.args.map ω)

theorem eval_congr {σ τ : Assignment} {g : TTGate}
  (h : ∀ {a}, a ∈ g.args → σ a = τ a) :
  g.eval σ = g.eval τ := by
  unfold eval
  congr 1
  apply List.map_congr_left
  intro a ha
  exact h ha

def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (allBoolLists n).map (false :: ·) ++ (allBoolLists n).map (true :: ·)

theorem mem_allBoolLists :
  ∀ {n : ℕ} {bs : List Bool}, bs ∈ allBoolLists n ↔ bs.length = n
  | 0, [] => by simp [allBoolLists]
  | 0, _ :: _ => by simp [allBoolLists]
  | n + 1, [] => by simp [allBoolLists]
  | n + 1, b :: bs => by
    cases b <;> simp [allBoolLists, mem_allBoolLists]

def rowClause (g : TTGate) (bs : List Bool) : Clause :=
  insert ⟨g.out, g.tt bs⟩ ((g.args.zip bs).map fun p => ⟨p.1, !p.2⟩).toFinset

def clausesList (g : TTGate) : List Clause :=
  (allBoolLists g.args.length).map g.rowClause

def clauses (g : TTGate) : CNF :=
  g.clausesList.toFinset

theorem rowClause_card_le {g : TTGate} {bs : List Bool} :
  (g.rowClause bs).card ≤ g.args.length + 1 := by
  unfold rowClause
  have h1 := Finset.card_insert_le (⟨g.out, g.tt bs⟩ : Literal)
    ((g.args.zip bs).map fun p => (⟨p.1, !p.2⟩ : Literal)).toFinset
  have h2 := List.toFinset_card_le ((g.args.zip bs).map fun p => (⟨p.1, !p.2⟩ : Literal))
  rw [List.length_map, List.length_zip] at h2
  have h3 : min g.args.length bs.length ≤ g.args.length := Nat.min_le_left _ _
  omega

theorem sat_rowClause_self {ω : Assignment} {g : TTGate}
  (h : (g.rowClause (g.args.map ω)).Sat ω) :
  ω g.out = g.eval ω := by
  unfold rowClause Clause.Sat at h
  obtain ⟨l, hl, h_eval⟩ := h
  rw [Finset.mem_insert] at hl
  rcases hl with rfl | hl
  · unfold Literal.eval at h_eval
    unfold eval
    cases h_tt : g.tt (g.args.map ω) <;> simp [h_tt] at h_eval ⊢ <;> exact h_eval
  · rw [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hl
    obtain ⟨i, hi, h_eq⟩ := List.mem_iff_getElem.mp hab
    have hi_a : i < g.args.length := by
      rw [List.length_zip, List.length_map] at hi
      omega
    have hi_b : i < (g.args.map ω).length := by
      rw [List.length_map]
      exact hi_a
    rw [List.getElem_zip] at h_eq
    have ha : g.args[i] = a := congrArg Prod.fst h_eq
    have hb : (g.args.map ω)[i] = b := congrArg Prod.snd h_eq
    rw [List.getElem_map, ha] at hb
    unfold Literal.eval at h_eval
    rw [← hb] at h_eval
    cases ω a <;> simp at h_eval

theorem sat_rowClause_of_eval {ω : Assignment} {g : TTGate} {bs : List Bool}
  (h_len : bs.length = g.args.length)
  (h_eval : ω g.out = g.eval ω) :
  (g.rowClause bs).Sat ω := by
  by_cases h_eq : bs = g.args.map ω
  · unfold rowClause Clause.Sat
    use ⟨g.out, g.tt bs⟩
    constructor
    · simp
    · unfold Literal.eval
      rw [h_eq, h_eval]
      unfold eval
      simp
  · have h_exists : ∃ i : ℕ, ∃ hi : i < g.args.length,
        ∃ hi' : i < bs.length, bs[i] ≠ ω g.args[i] := by
      by_contra h_all
      push Not at h_all
      apply h_eq
      apply List.ext_getElem
      · rw [List.length_map, h_len]
      · intro i hi_b hi_m
        have hi_a : i < g.args.length := by
          rw [List.length_map] at hi_m
          exact hi_m
        rw [List.getElem_map]
        exact h_all i hi_a hi_b
    obtain ⟨i, hi_a, hi_b, h_ne⟩ := h_exists
    have hi_zip : i < (g.args.zip bs).length := by
      rw [List.length_zip]
      omega
    have h_mem_zip : (g.args[i], bs[i]) ∈ g.args.zip bs := by
      rw [← List.getElem_zip (i := i) (h := hi_zip)]
      exact List.getElem_mem hi_zip
    unfold rowClause Clause.Sat
    use ⟨g.args[i], !bs[i]⟩
    constructor
    · apply Finset.mem_insert_of_mem
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨(g.args[i], bs[i]), h_mem_zip, rfl⟩
    · unfold Literal.eval
      cases h1 : ω g.args[i] <;> cases h2 : bs[i] <;> simp_all

theorem sat_clauses {ω : Assignment} {g : TTGate} :
  g.clauses.Sat ω ↔ ω g.out = g.eval ω := by
  constructor
  · intro h_sat
    apply sat_rowClause_self
    apply h_sat
    unfold clauses clausesList
    rw [List.mem_toFinset, List.mem_map]
    use g.args.map ω
    simp [mem_allBoolLists, List.length_map]
  · intro h_eval c hc
    unfold clauses clausesList at hc
    rw [List.mem_toFinset, List.mem_map] at hc
    obtain ⟨bs, hbs, rfl⟩ := hc
    exact sat_rowClause_of_eval (mem_allBoolLists.mp hbs) h_eval

theorem vars_rowClause {g : TTGate} {bs : List Bool} {v : Variable}
  (hv : v ∈ (g.rowClause bs).vars) :
  v = g.out ∨ v ∈ g.args := by
  rw [Clause.mem_vars] at hv
  obtain ⟨l, hl, rfl⟩ := hv
  unfold rowClause at hl
  rw [Finset.mem_insert] at hl
  rcases hl with rfl | hl
  · exact Or.inl rfl
  · rw [List.mem_toFinset, List.mem_map] at hl
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hl
    right
    exact (List.of_mem_zip hab).left

theorem vars_clauses {g : TTGate} {v : Variable}
  (hv : v ∈ g.clauses.vars) :
  v = g.out ∨ v ∈ g.args := by
  rw [CNF.mem_vars] at hv
  obtain ⟨c, hc, hvc⟩ := hv
  unfold clauses clausesList at hc
  rw [List.mem_toFinset, List.mem_map] at hc
  obtain ⟨bs, _, rfl⟩ := hc
  exact vars_rowClause hvc

end TTGate

def ttTseitinGatesList (gl : List TTGate) : List Clause :=
  gl.flatMap TTGate.clausesList

def ttTseitinGates (gl : List TTGate) : CNF :=
  (ttTseitinGatesList gl).toFinset

def ttGateOutputs (gl : List TTGate) : VarSet :=
  (gl.map TTGate.out).toFinset

def runTTGates : List TTGate → Assignment → Assignment
  | [], ω => ω
  | g :: rest, ω => runTTGates rest (Function.update ω g.out (g.eval ω))

def TTGatesWellFormed : VarSet → List TTGate → Prop
  | _, [] => True
  | V, g :: rest =>
    (∀ {a}, a ∈ g.args → a ∈ V) ∧ g.out ∉ V ∧ TTGatesWellFormed (insert g.out V) rest

def TTGatesConsistent (ω : Assignment) (gl : List TTGate) : Prop :=
  ∀ {g}, g ∈ gl → ω g.out = g.eval ω

theorem ttTseitinGates_nil :
  ttTseitinGates [] = ∅ := by
  simp [ttTseitinGates, ttTseitinGatesList]

theorem ttTseitinGates_cons {g : TTGate} {rest : List TTGate} :
  ttTseitinGates (g :: rest) = g.clauses ∪ ttTseitinGates rest := by
  unfold ttTseitinGates ttTseitinGatesList TTGate.clauses
  simp [List.flatMap_cons]

theorem sat_ttTseitinGates {ω : Assignment} :
  ∀ {gl : List TTGate}, (ttTseitinGates gl).Sat ω ↔ TTGatesConsistent ω gl
  | [] => by simp [ttTseitinGates_nil, TTGatesConsistent]
  | g :: rest => by
    rw [ttTseitinGates_cons, CNF.sat_union, TTGate.sat_clauses, sat_ttTseitinGates]
    unfold TTGatesConsistent
    simp [List.mem_cons, or_imp, forall_and]

theorem runTTGates_frame {v : Variable} :
  ∀ {gl : List TTGate} {ω : Assignment},
    (∀ {g}, g ∈ gl → g.out ≠ v) → runTTGates gl ω v = ω v
  | [], _, _ => rfl
  | g :: rest, ω, h => by
    unfold runTTGates
    have h_ne : g.out ≠ v := h (List.mem_cons_self ..)
    have h_rest : ∀ {g'}, g' ∈ rest → g'.out ≠ v := by
      intro g' hg'
      exact h (List.mem_cons_of_mem g hg')
    rw [runTTGates_frame h_rest, Function.update_of_ne h_ne.symm]

theorem TTGatesWellFormed.out_not_mem :
  ∀ {gl : List TTGate} {V : VarSet},
    TTGatesWellFormed V gl → ∀ {g}, g ∈ gl → g.out ∉ V
  | [], _, _, _, hg => by simp at hg
  | g :: rest, V, h_wf, g', hg' => by
    obtain ⟨_, hout, h_rest⟩ := h_wf
    rw [List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact hout
    · intro hmem
      exact out_not_mem h_rest hg' (Finset.mem_insert_of_mem hmem)

theorem TTGatesWellFormed.arg_mem :
  ∀ {gl : List TTGate} {V : VarSet},
    TTGatesWellFormed V gl →
    ∀ {g}, g ∈ gl → ∀ {a}, a ∈ g.args → a ∈ V ∨ a ∈ ttGateOutputs gl
  | [], _, _, _, hg, _, _ => by simp at hg
  | g :: rest, V, h_wf, g', hg', a, ha => by
    obtain ⟨h_args, _, h_rest⟩ := h_wf
    rw [List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact Or.inl (h_args ha)
    · rcases arg_mem h_rest hg' ha with hV | hOut
      · rw [Finset.mem_insert] at hV
        rcases hV with rfl | hV
        · right
          unfold ttGateOutputs
          simp
        · exact Or.inl hV
      · right
        unfold ttGateOutputs at hOut ⊢
        simp [List.mem_toFinset] at hOut ⊢
        exact Or.inr hOut

theorem TTGatesWellFormed.runTTGates_consistent :
  ∀ {gl : List TTGate} {V : VarSet} {ω : Assignment},
    TTGatesWellFormed V gl → TTGatesConsistent (runTTGates gl ω) gl := by
  intro gl
  induction gl with
  | nil =>
    intro V ω _ g hg
    simp at hg
  | cons g rest ih =>
    intro V ω h_wf
    obtain ⟨h_args, h_out, h_rest⟩ := h_wf
    let ω' := Function.update ω g.out (g.eval ω)
    have h_rest_cons : TTGatesConsistent (runTTGates rest ω') rest :=
      ih h_rest
    intro g' hg'
    rw [List.mem_cons] at hg'
    rcases hg' with h_eq | hg'
    · rw [h_eq]
      have h_no_out : ∀ {g''}, g'' ∈ rest → g''.out ≠ g.out := by
        intro g'' hg'' h_eq
        apply out_not_mem h_rest hg''
        rw [h_eq]
        exact Finset.mem_insert_self ..
      have h_no_arg : ∀ {a}, a ∈ g.args → ∀ {g''}, g'' ∈ rest → g''.out ≠ a := by
        intro a ha g'' hg'' h_eq
        apply out_not_mem h_rest hg''
        rw [h_eq]
        exact Finset.mem_insert_of_mem (h_args ha)
      have h_out_val : runTTGates (g :: rest) ω g.out = g.eval ω := by
        unfold runTTGates
        rw [runTTGates_frame h_no_out]
        simp
      rw [h_out_val]
      apply TTGate.eval_congr
      intro a ha
      have ha_ne : a ≠ g.out := by
        intro h_eq
        rw [h_eq] at ha
        exact h_out (h_args ha)
      unfold runTTGates
      rw [runTTGates_frame (h_no_arg ha)]
      simp [ha_ne]
    · exact h_rest_cons hg'

theorem TTGatesWellFormed.consistent_unique :
  ∀ {gl : List TTGate} {V : VarSet} {σ τ : Assignment},
    TTGatesWellFormed V gl → TTGatesConsistent σ gl → TTGatesConsistent τ gl →
    (∀ {v}, v ∈ V → σ v = τ v) → ∀ {g}, g ∈ gl → σ g.out = τ g.out
  | [], _, _, _, _, _, _, _, _, hg => by simp at hg
  | g :: rest, V, σ, τ, h_wf, hσ, hτ, h_eq, g', hg' => by
    obtain ⟨h_args, _, h_rest⟩ := h_wf
    have h_out : σ g.out = τ g.out := by
      rw [hσ (List.mem_cons_self ..), hτ (List.mem_cons_self ..)]
      exact TTGate.eval_congr fun ha => h_eq (h_args ha)
    rw [List.mem_cons] at hg'
    rcases hg' with rfl | hg'
    · exact h_out
    · apply consistent_unique h_rest (fun hg => hσ (List.mem_cons_of_mem g hg))
        (fun hg => hτ (List.mem_cons_of_mem g hg)) ?_ hg'
      intro v hv
      rw [Finset.mem_insert] at hv
      rcases hv with rfl | hv
      · exact h_out
      · exact h_eq hv

theorem TTGatesWellFormed.runTTGates_input {gl : List TTGate} {V : VarSet} {ω : Assignment}
  (h_wf : TTGatesWellFormed V gl) {v : Variable} (hv : v ∈ V) :
  runTTGates gl ω v = ω v := by
  apply runTTGates_frame
  intro g hg h_eq
  rw [← h_eq] at hv
  exact out_not_mem h_wf hg hv

theorem TTGatesWellFormed.total {gl : List TTGate} {V : VarSet} {ω : Assignment}
  (h_wf : TTGatesWellFormed V gl) :
  (ttTseitinGates gl).ProjSat ω V := by
  use runTTGates gl ω
  constructor
  · rw [sat_ttTseitinGates]
    exact h_wf.runTTGates_consistent
  · intro v hv
    exact h_wf.runTTGates_input hv

theorem mem_vars_ttTseitinGates {v : Variable} :
  ∀ {gl : List TTGate}, v ∈ (ttTseitinGates gl).vars →
    ∃ g ∈ gl, v = g.out ∨ v ∈ g.args
  | [], hv => by simp [ttTseitinGates_nil] at hv
  | g :: rest, hv => by
    rw [ttTseitinGates_cons, CNF.vars_union, Finset.mem_union] at hv
    rcases hv with hv | hv
    · use g
      constructor
      · simp
      · exact TTGate.vars_clauses hv
    · obtain ⟨g', hg', hvg'⟩ := mem_vars_ttTseitinGates hv
      use g'
      simp [List.mem_cons_of_mem g hg', hvg']

theorem TTGatesWellFormed.vars_ttTseitinGates_subset {gl : List TTGate} {V : VarSet}
  (h_wf : TTGatesWellFormed V gl) :
  (ttTseitinGates gl).vars ⊆ V ∪ ttGateOutputs gl := by
  intro v hv
  obtain ⟨g, hg, hvg⟩ := mem_vars_ttTseitinGates hv
  rw [Finset.mem_union]
  rcases hvg with rfl | h_arg
  · right
    unfold ttGateOutputs
    rw [List.mem_toFinset, List.mem_map]
    use g
  · exact h_wf.arg_mem hg h_arg

end LeanZKCEC
