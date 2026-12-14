import LeanZKCEC.Protocol.Ideal

namespace LeanZKCEC

namespace Protocol

open Polynomial Encoding
open scoped Classical

section P2

variable {F : Type*} [Field F] [Fintype F]

def P2Init (P : Params F) (secClauses : List Clause) : List Clause :=
  P.pubClauses ++ secClauses

theorem P2Init_toFinset {P : Params F} {secClauses : List Clause} :
  (P2Init P secClauses).toFinset = P.I.Φpub ∪ secClauses.toFinset := by
  unfold P2Init
  rw [List.toFinset_append, P.pubClauses_eq]

theorem P2Init_in_domain {P : Params F} {secClauses : List Clause}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain) :
  ∀ c ∈ P2Init P secClauses, c ⊆ P.litDomain := by
  intro c hc
  unfold P2Init at hc
  rw [List.mem_append] at hc
  rcases hc with hc_pub | hc_sec
  · exact P.pub_in_domain c hc_pub
  · exact h_dom hc_sec

structure P2Witness (F : Type*) [Semiring F] where
  steps : List (PolyStep F)

def P2StepDegOK (P : Params F) (known : List Clause) (s : PolyStep F) : Prop :=
  s.resolvent ⊆ P.litDomain ∧
  s.pivot ∈ P.litDomain ∧
  s.pivot.neg ∈ P.litDomain ∧
  s.resolvent.card + 1 ≤ P.degBound ∧
  ∃ c c', known[s.left]? = some c ∧ known[s.right]? = some c' ∧
    c.card + s.qLeft.natDegree ≤ P.degBound ∧
    c'.card + s.qRight.natDegree ≤ P.degBound

def P2StepEval (P : Params F) (known : List Clause) (s : PolyStep F) (χ : F) : Prop :=
  ∃ c c', known[s.left]? = some c ∧ known[s.right]? = some c' ∧
    PolyResStepEval P.enc c c' s.resolvent s.pivot s.qLeft s.qRight χ

def P2StepsDegOK (P : Params F) : List Clause → List (PolyStep F) → Prop
  | _, [] => True
  | known, s :: ss =>
      P2StepDegOK P known s ∧ P2StepsDegOK P (known ++ [s.resolvent]) ss

def P2StepsEval (P : Params F) : List Clause → List (PolyStep F) → F → Prop
  | _, [], _ => True
  | known, s :: ss, χ =>
      P2StepEval P known s χ ∧ P2StepsEval P (known ++ [s.resolvent]) ss χ

def P2LastDegOK (P : Params F) (wit : P2Witness F) : Prop :=
  ∃ s, wit.steps.getLast? = some s ∧ s.resolvent.card ≤ P.degBound

def P2LastEval (P : Params F) (wit : P2Witness F) (χ : F) : Prop :=
  ∃ s, wit.steps.getLast? = some s ∧ (clausePoly P.enc s.resolvent).eval χ = 1

def P2DegOK (P : Params F) (secClauses : List Clause) (wit : P2Witness F) : Prop :=
  P2StepsDegOK P (P2Init P secClauses) wit.steps ∧ P2LastDegOK P wit

def P2Eval (P : Params F) (secClauses : List Clause) (wit : P2Witness F) (χ : F) : Prop :=
  P2StepsEval P (P2Init P secClauses) wit.steps χ ∧ P2LastEval P wit χ

def P2Verify (P : Params F) (secClauses : List Clause) (wit : P2Witness F) (χ : F) : Prop :=
  P2DegOK P secClauses wit ∧ P2Eval P secClauses wit χ

private theorem exists_append_of_getLast?_eq_some {α : Type*} {xs : List α} {x : α}
  (h : xs.getLast? = some x) :
  ∃ pre : List α, xs = pre ++ [x] := by
  have hne : xs ≠ [] := by
    intro h_nil
    rw [h_nil] at h
    simp at h
  use xs.dropLast
  have h_last : xs.getLast hne = x := by
    rw [List.getLast?_eq_some_getLast hne] at h
    exact Option.some.inj h
  rw [← h_last]
  exact (List.dropLast_append_getLast hne).symm

private theorem stepsIn_of_p2StepsDegOK {P : Params F} :
  ∀ {known : List Clause} {steps : List (PolyStep F)},
    P2StepsDegOK P known steps → StepsIn P.litDomain steps
  | _, [], _ => by
    intro s hs
    simp at hs
  | known, s :: ss, h_deg => by
    obtain ⟨h_s, h_ss⟩ := h_deg
    have h_rest := stepsIn_of_p2StepsDegOK h_ss
    intro s' hs'
    rw [List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · exact ⟨h_s.1, h_s.2.1, h_s.2.2.1⟩
    · exact h_rest s' hs'

private theorem p2StepsDegOK_and_eval_of_polyValidFrom {P : Params F} :
  ∀ {known : List Clause} {steps : List (PolyStep F)},
    StepsIn P.litDomain steps →
    (∀ {s}, s ∈ steps → s.resolvent.card + 1 ≤ P.degBound) →
    PolyValidFrom P.enc known steps →
    P2StepsDegOK P known steps ∧ ∀ {χ : F}, P2StepsEval P known steps χ
  | _, [], _, _, _ => ⟨trivial, fun {_} => trivial⟩
  | known, s :: ss, h_in, h_deg, h_vf => by
    obtain ⟨h_s_val, h_ss_val⟩ := h_vf
    obtain ⟨c, c', hc, hc', h_poly⟩ := h_s_val
    have hs_in := h_in s (List.mem_cons_self ..)
    have hs_deg := h_deg (List.mem_cons_self ..)
    have hss_in : StepsIn P.litDomain ss := fun s' hs' => h_in s' (List.mem_cons_of_mem s hs')
    have hss_deg : ∀ {s'}, s' ∈ ss → s'.resolvent.card + 1 ≤ P.degBound :=
      fun hs' => h_deg (List.mem_cons_of_mem s hs')
    obtain ⟨h_ss_degOK, h_ss_eval⟩ :=
      p2StepsDegOK_and_eval_of_polyValidFrom hss_in hss_deg h_ss_val
    have h_ql : c.card + s.qLeft.natDegree ≤ P.degBound := by
      rw [h_poly.natDegree_qLeft]
      exact hs_deg
    have h_qr : c'.card + s.qRight.natDegree ≤ P.degBound := by
      rw [h_poly.natDegree_qRight]
      exact hs_deg
    constructor
    · constructor
      · refine ⟨hs_in.1, hs_in.2.1, hs_in.2.2, hs_deg, ?_⟩
        use c, c'
      · exact h_ss_degOK
    · intro χ
      exact ⟨⟨c, c', hc, hc', h_poly.eval χ⟩, h_ss_eval⟩

theorem exists_p2Witness_of_polyRefutation
  {P : Params F} {secClauses : List Clause} {psteps : List (PolyStep F)}
  (h_in : StepsIn P.litDomain psteps)
  (h_deg : ∀ {s}, s ∈ psteps → s.resolvent.card + 1 ≤ P.degBound)
  (h_ref : PolyRefutation P.enc (P2Init P secClauses) psteps) :
  ∃ wit : P2Witness F, ∀ {χ : F}, P2Verify P secClauses wit χ := by
  obtain ⟨h_vf, pre, s, h_eq, h_one⟩ := h_ref
  obtain ⟨h_steps_deg, h_steps_eval⟩ :=
    p2StepsDegOK_and_eval_of_polyValidFrom h_in h_deg h_vf
  have h_last : psteps.getLast? = some s := by
    rw [h_eq]
    simp
  have hs_mem : s ∈ psteps := by
    rw [h_eq]
    simp
  have hs_deg : s.resolvent.card ≤ P.degBound := by
    have h1 := h_deg hs_mem
    omega
  use ⟨psteps⟩
  intro χ
  constructor
  · exact ⟨h_steps_deg, s, h_last, hs_deg⟩
  · constructor
    · exact h_steps_eval
    · use s
      constructor
      · exact h_last
      · rw [h_one, eval_one]

theorem p2_complete_of_polyRefutation
  {P : Params F} {secClauses : List Clause} {psteps : List (PolyStep F)}
  (h_in : StepsIn P.litDomain psteps)
  (h_deg : ∀ {s}, s ∈ psteps → s.resolvent.card + 1 ≤ P.degBound)
  (h_ref : PolyRefutation P.enc (P2Init P secClauses) psteps) :
  ∃ wit : P2Witness F, prob (P2Verify P secClauses wit) = 1 := by
  obtain ⟨wit, hwit⟩ := exists_p2Witness_of_polyRefutation h_in h_deg h_ref
  use wit
  apply prob_of_forall
  intro χ
  exact hwit

private theorem exists_pivot_in_domain {S : LitSet} {c c' r : Clause}
  (hc : c ⊆ S) (hc' : c' ⊆ S)
  (h_neg : ∀ {l}, l ∈ S → l.neg ∈ S) (h_ne : S.Nonempty)
  (h_res : ResolutionStep c c' r) :
  ∃ p : Literal, p ∈ S ∧ p.neg ∈ S ∧ c ⊆ insert p r ∧ c' ⊆ insert p.neg r := by
  obtain ⟨p, h_sub, h_sub'⟩ := h_res
  by_cases hp : p ∈ c
  · exact ⟨p, hc hp, h_neg (hc hp), h_sub, h_sub'⟩
  · by_cases hp' : p.neg ∈ c'
    · have hp_in : p ∈ S := by
        have h1 := h_neg (hc' hp')
        simpa [Literal.neg_neg] using h1
      exact ⟨p, hp_in, hc' hp', h_sub, h_sub'⟩
    · obtain ⟨l₀, hl₀⟩ := h_ne
      have hc_r : c ⊆ r := by
        intro l hl
        have h1 := h_sub hl
        rw [Finset.mem_insert] at h1
        rcases h1 with rfl | h1
        · exact False.elim (hp hl)
        · exact h1
      have hc'_r : c' ⊆ r := by
        intro l hl
        have h1 := h_sub' hl
        rw [Finset.mem_insert] at h1
        rcases h1 with rfl | h1
        · exact False.elim (hp' hl)
        · exact h1
      exact ⟨l₀, hl₀, h_neg hl₀,
        hc_r.trans (Finset.subset_insert l₀ r),
        hc'_r.trans (Finset.subset_insert l₀.neg r)⟩

omit [Fintype F] in
private theorem exists_polyValidFrom_in_domain {S : LitSet} {enc : Literal → F}
  (h_neg : ∀ {l}, l ∈ S → l.neg ∈ S) (h_ne : S.Nonempty) :
  ∀ {steps : List Step} {known : List Clause},
    (∀ c ∈ known, c ⊆ S) →
    (∀ {s}, s ∈ steps → s.resolvent ⊆ S) →
    ValidFrom known steps →
    ∃ psteps : List (PolyStep F),
      psteps.map PolyStep.toStep = steps ∧
      StepsIn S psteps ∧
      PolyValidFrom enc known psteps
  | [], _, _, _, _ => ⟨[], rfl, fun _ hs => by simp at hs, trivial⟩
  | s :: ss, known, h_known, h_res_in, h_vf => by
    obtain ⟨h_step, h_rest⟩ := h_vf
    obtain ⟨c, c', hc, hc', h_res⟩ := h_step
    have hc_S : c ⊆ S := h_known c (mem_of_getElem?_eq_some hc)
    have hc'_S : c' ⊆ S := h_known c' (mem_of_getElem?_eq_some hc')
    obtain ⟨p, hp_S, hp_neg_S, h_sub, h_sub'⟩ :=
      exists_pivot_in_domain hc_S hc'_S h_neg h_ne h_res
    let ps : PolyStep F := ⟨
      s.left, s.right, s.resolvent, p,
      cofactorPoly enc c s.resolvent p,
      cofactorPoly enc c' s.resolvent p.neg
    ⟩
    have hs_S : s.resolvent ⊆ S := h_res_in (List.mem_cons_self ..)
    have h_known' : ∀ c ∈ known ++ [s.resolvent], c ⊆ S := by
      intro c₀ hc₀
      rw [List.mem_append] at hc₀
      rcases hc₀ with hc₀ | hc₀
      · exact h_known c₀ hc₀
      · rw [List.mem_singleton] at hc₀
        rw [hc₀]
        exact hs_S
    have h_rest_S : ∀ {s'}, s' ∈ ss → s'.resolvent ⊆ S :=
      fun hs' => h_res_in (List.mem_cons_of_mem s hs')
    obtain ⟨pss, h_map_rest, h_in_rest, h_vf_rest⟩ :=
      exists_polyValidFrom_in_domain (enc := enc) h_neg h_ne h_known' h_rest_S h_rest
    use ps :: pss
    constructor
    · simp [ps, PolyStep.toStep, h_map_rest]
    · constructor
      · intro s' hs'
        rw [List.mem_cons] at hs'
        rcases hs' with rfl | hs'
        · exact ⟨hs_S, hp_S, hp_neg_S⟩
        · exact h_in_rest s' hs'
      · constructor
        · use c, c'
          constructor
          · exact hc
          · constructor
            · exact hc'
            · exact polyResStepWith_of_subset h_sub h_sub'
        · exact h_vf_rest

theorem p2_complete
  {P : Params F} {secClauses : List Clause} {steps : List Step}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_neg : ∀ {l}, l ∈ P.litDomain → l.neg ∈ P.litDomain)
  (h_ne : P.litDomain.Nonempty)
  (h_steps_dom : ∀ {s}, s ∈ steps → s.resolvent ⊆ P.litDomain)
  (h_steps_deg : ∀ {s}, s ∈ steps → s.resolvent.card + 1 ≤ P.degBound)
  (h_ref : Refutation (P2Init P secClauses) steps) :
  ∃ wit : P2Witness F, prob (P2Verify P secClauses wit) = 1 := by
  obtain ⟨h_vf, pre, s, h_eq, h_empty⟩ := h_ref
  obtain ⟨psteps, h_map, h_in, h_pvf⟩ :=
    exists_polyValidFrom_in_domain (enc := P.enc) h_neg h_ne
      (P2Init_in_domain h_dom) h_steps_dom h_vf
  have h_psteps_deg : ∀ {ps}, ps ∈ psteps → ps.resolvent.card + 1 ≤ P.degBound := by
    intro ps hps
    have h_mem : ps.toStep ∈ steps := by
      rw [← h_map]
      exact List.mem_map_of_mem hps
    exact h_steps_deg h_mem
  have h_pref : PolyRefutation P.enc (P2Init P secClauses) psteps := by
    constructor
    · exact h_pvf
    · obtain ⟨ppre, tail, h_peq, _, h_tail⟩ := List.map_eq_append_iff.mp (h_map.trans h_eq)
      rcases tail with _ | ⟨ps, _ | _⟩
      · simp at h_tail
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h_tail
        use ppre, ps
        constructor
        · exact h_peq
        · have h_res_empty : ps.resolvent = ∅ := (congrArg Step.resolvent h_tail).trans h_empty
          rw [h_res_empty, clausePoly_empty]
      · simp at h_tail
  exact p2_complete_of_polyRefutation h_in h_psteps_deg h_pref

private theorem prob_p2StepsEval_of_not_valid
  {P : Params F} :
  ∀ {known : List Clause} {steps : List (PolyStep F)},
    P2StepsDegOK P known steps →
    ¬ PolyValidFrom P.enc known steps →
    prob (P2StepsEval P known steps) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ)
  | _, [], _, h_not => False.elim (h_not trivial)
  | known, s :: ss, h_deg, h_not => by
    obtain ⟨h_s_deg, h_ss_deg⟩ := h_deg
    by_cases h_s_val : PolyStepValid P.enc known s
    · have h_ss_not : ¬ PolyValidFrom P.enc (known ++ [s.resolvent]) ss := by
        intro h_ss_val
        exact h_not ⟨h_s_val, h_ss_val⟩
      have h_mono :
          prob (P2StepsEval P known (s :: ss)) ≤
          prob (P2StepsEval P (known ++ [s.resolvent]) ss) := by
        apply prob_mono
        intro χ hχ
        exact hχ.right
      exact h_mono.trans (prob_p2StepsEval_of_not_valid h_ss_deg h_ss_not)
    · obtain ⟨_, _, _, hd_res, c, c', hc, hc', hd_l, hd_r⟩ := h_s_deg
      have h_not_res :
          ¬ PolyResStepWith P.enc c c' s.resolvent s.pivot s.qLeft s.qRight := by
        intro h_res
        exact h_s_val ⟨c, c', hc, hc', h_res⟩
      have h_mono :
          prob (P2StepsEval P known (s :: ss)) ≤
          prob (fun χ : F =>
            PolyResStepEval P.enc c c' s.resolvent s.pivot s.qLeft s.qRight χ) := by
        apply prob_mono
        intro χ hχ
        obtain ⟨c₁, c₁', hc₁, hc₁', h_eval⟩ := hχ.left
        rw [hc] at hc₁
        rw [hc'] at hc₁'
        have h1 : c = c₁ := Option.some.inj hc₁
        have h2 : c' = c₁' := Option.some.inj hc₁'
        rw [h1, h2]
        exact h_eval
      exact h_mono.trans (prob_polyResStepEval_of_not_valid h_not_res hd_l hd_r hd_res)

theorem p2_sound
  {P : Params F} {secClauses : List Clause} {wit : P2Witness F}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_sat : CNF.Satisfiable (P.I.Φpub ∪ secClauses.toFinset)) :
  prob (P2Verify P secClauses wit) ≤ (P.degBound : ℚ) / (Fintype.card F : ℚ) := by
  by_cases h_deg : P2DegOK P secClauses wit
  · obtain ⟨h_steps_deg, h_last_deg⟩ := h_deg
    have h_steps_in : StepsIn P.litDomain wit.steps := stepsIn_of_p2StepsDegOK h_steps_deg
    have h_init_dom : ∀ c ∈ P2Init P secClauses, c ⊆ P.litDomain := P2Init_in_domain h_dom
    have h_not_ref : ¬ PolyRefutation P.enc (P2Init P secClauses) wit.steps := by
      intro h_ref
      have h_unsat : CNF.Unsatisfiable (P2Init P secClauses).toFinset :=
        h_ref.unsat P.enc_injOn h_init_dom h_steps_in
      rw [P2Init_toFinset] at h_unsat
      exact h_unsat h_sat
    by_cases h_vf : PolyValidFrom P.enc (P2Init P secClauses) wit.steps
    · obtain ⟨s, h_last, hs_deg⟩ := h_last_deg
      obtain ⟨pre, h_eq⟩ := exists_append_of_getLast?_eq_some h_last
      have h_ne_one : clausePoly P.enc s.resolvent ≠ (1 : Polynomial F) := by
        intro h_one
        exact h_not_ref ⟨h_vf, pre, s, h_eq, h_one⟩
      have h_d1 : (clausePoly P.enc s.resolvent).natDegree ≤ P.degBound := by
        rw [clausePoly_natDegree]
        exact hs_deg
      have h_d2 : (1 : Polynomial F).natDegree ≤ P.degBound := by
        simp
      have h_mono :
          prob (P2Verify P secClauses wit) ≤
          prob (fun χ : F =>
            (clausePoly P.enc s.resolvent).eval χ = (1 : Polynomial F).eval χ) := by
        apply prob_mono
        intro χ hχ
        obtain ⟨s', h_last', h_ev⟩ := hχ.right.right
        rw [h_last] at h_last'
        have hs_eq : s = s' := Option.some.inj h_last'
        rw [hs_eq]
        simpa [eval_one] using h_ev
      exact h_mono.trans (prob_eval_eq_le_of_deg h_ne_one h_d1 h_d2)
    · have h_mono :
          prob (P2Verify P secClauses wit) ≤
          prob (P2StepsEval P (P2Init P secClauses) wit.steps) := by
        apply prob_mono
        intro χ hχ
        exact hχ.right.left
      exact h_mono.trans (prob_p2StepsEval_of_not_valid h_steps_deg h_vf)
  · apply prob_le_div_of_false
    intro χ hχ
    exact h_deg hχ.left

theorem unsat_of_p2_prob_gt
  {P : Params F} {secClauses : List Clause} {wit : P2Witness F}
  (h_dom : ∀ {c}, c ∈ secClauses → c ⊆ P.litDomain)
  (h_prob : (P.degBound : ℚ) / (Fintype.card F : ℚ) < prob (P2Verify P secClauses wit)) :
  CNF.Unsatisfiable (P.I.Φpub ∪ secClauses.toFinset) := by
  by_contra h_not_unsat
  exact not_lt_of_ge (p2_sound h_dom (not_not.mp h_not_unsat)) h_prob

end P2

end Protocol

end LeanZKCEC
