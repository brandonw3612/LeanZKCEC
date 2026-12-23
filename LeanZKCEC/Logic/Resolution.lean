import LeanZKCEC.Logic.Vars

namespace LeanZKCEC

def ResolutionStep (c c' r : Clause) : Prop :=
  ∃ p : Literal, c ⊆ insert p r ∧ c' ⊆ insert p.neg r

def resolve (c c' : Clause) (p : Literal) : Clause :=
  (c.erase p) ∪ (c'.erase p.neg)

theorem resolutionStep_resolve {c c' : Clause} {p : Literal} :
  ResolutionStep c c' (resolve c c' p) := by
  unfold ResolutionStep
  refine ⟨p, ?_, ?_⟩ <;> intro l hl
  · by_cases h : l = p <;> simp_all [resolve]
  · by_cases h : l = p.neg <;> simp_all [resolve]

theorem ResolutionStep.sound {c c' r : Clause} {ω : Assignment}
  (hr : ResolutionStep c c' r) (h : c.Sat ω) (h' : c'.Sat ω) :
  r.Sat ω := by
  unfold Clause.Sat ResolutionStep at *
  obtain ⟨p, hc, hc'⟩ := hr
  rcases p.eval_or_eval_neg (ω := ω) with hp | hp
  · obtain ⟨l, hl, h_l_eval⟩ := h'
    have hl := hc' hl
    simp at hl
    rcases hl with rfl | hl
    · simp_all
    · exact ⟨l, hl, h_l_eval⟩
  · obtain ⟨l, hl, h_l_eval⟩ := h
    have hl := hc hl
    simp at hl
    rcases hl with rfl | hl
    · simp_all
    · exact ⟨l, hl, h_l_eval⟩

inductive Derivable (Φ : CNF) : Clause → Prop
  | input {c : Clause} : c ∈ Φ → Derivable Φ c
  | resolution {c c' r : Clause} :
    Derivable Φ c → Derivable Φ c' → ResolutionStep c c' r → Derivable Φ r

theorem Derivable.sound {Φ : CNF} {c : Clause} {ω : Assignment}
  (h : Derivable Φ c) (h_sat : Φ.Sat ω) :
  c.Sat ω := by
  induction h with
  | input hc => next c => exact h_sat hc
  | resolution h_c_der h_c'_der hr ih_c ih_c' => exact hr.sound ih_c ih_c'

theorem Derivable.unsat {Φ : CNF} (h : Derivable Φ ∅) :
  Φ.Unsatisfiable := by
  rw [CNF.unsat_iff]
  intro ω hω
  exact Clause.not_sat_empty (h.sound hω)

theorem Derivable.mono {Φ Ψ : CNF} {c : Clause}
  (h : Derivable Φ c) (h_sub : Φ ⊆ Ψ) :
  Derivable Ψ c := by
  induction h with
  | input hc => exact Derivable.input (h_sub hc)
  | resolution h_c_der h_c'_der hr ih_c ih_c' => exact Derivable.resolution ih_c ih_c' hr

theorem Derivable.of_unsat {Φ : CNF} (h : Φ.Unsatisfiable) :
  ∀ {vs : VarList} {S : VarSet} {ω : Assignment} {r : Clause},
    Φ.vars ⊆ S ∪ vs.toFinset → (∀ {v}, v ∈ S → ⟨v, !ω v⟩ ∈ r) → Derivable Φ r
  | [], S, ω, r, h_vars, h_r => by
    have h_not : ¬ Φ.Sat ω := CNF.unsat_iff.mp h
    unfold CNF.Sat at h_not
    push Not at h_not
    obtain ⟨c, hc, h_c⟩ := h_not
    have h_sub : c ⊆ r := by
      intro l hl
      have hv : l.var ∈ S := by
        simpa using h_vars (CNF.clause_vars_subset hc (Clause.vars_mem_vars hl))
      have h_l : l = ⟨l.var, !ω l.var⟩ := by
        by_contra h_ne
        apply h_c
        refine ⟨l, hl, ?_⟩
        obtain ⟨v, b⟩ := l
        cases b <;> cases h_v : ω v <;> simp_all [Literal.eval]
      rw [h_l]
      exact h_r hv
    have h_sub' {p : Literal} : c ⊆ insert p r := h_sub.trans (Finset.subset_insert p r)
    exact .resolution (.input hc) (.input hc) ⟨⟨0, true⟩, h_sub', h_sub'⟩
  | v :: vs, S, ω, r, h_vars, h_r => by
    have h_branch (b : Bool) : Derivable Φ (insert ⟨v, !b⟩ r) := by
      apply of_unsat h (vs := vs) (S := insert v S) (ω := Function.update ω v b)
      · intro u hu
        have := h_vars hu
        simp at this ⊢
        tauto
      · intro u hu
        by_cases h_eq : u = v
        · simp [h_eq]
        · simp only [Finset.mem_insert, h_eq, false_or] at hu
          simp [h_eq, h_r hu]
    exact .resolution (h_branch false) (h_branch true)
      ⟨⟨v, true⟩, Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem derivable_empty_iff_unsat {Φ : CNF} :
  Derivable Φ ∅ ↔ Φ.Unsatisfiable := by
  constructor
  · exact Derivable.unsat
  · intro h
    apply Derivable.of_unsat h (vs := Φ.vars.toList) (S := ∅) (ω := fun _ => false) <;> simp


structure Step where
  left : ℕ
  right : ℕ
  resolvent : Clause

def StepValid (known : List Clause) (s : Step) : Prop :=
  ∃ c c', known[s.left]? = some c ∧ known[s.right]? = some c' ∧
          ResolutionStep c c' s.resolvent

def ValidFrom : List Clause → List Step → Prop
  | _, [] => True
  | known, s :: ss => StepValid known s ∧ ValidFrom (known ++ [s.resolvent]) ss

def Refutation (init : List Clause) (steps : List Step) : Prop :=
  ValidFrom init steps ∧ ∃ pre s, steps = pre ++ [s] ∧ s.resolvent = ∅

theorem mem_of_getElem?_eq_some {l : List Clause} {n : ℕ} {c : Clause}
  (h : l[n]? = some c) : c ∈ l :=
  List.mem_iff_getElem?.mpr ⟨n, h⟩

theorem ValidFrom.derivable {Φ : CNF} {steps : List Step} :
  ∀ {known : List Clause}, ValidFrom known steps → (∀ {c}, c ∈ known → Derivable Φ c) →
    ∀ {s}, s ∈ steps → Derivable Φ s.resolvent := by
  induction steps with intro known h_vf h_der s' hs'
  | nil =>
    simp at hs'
  | cons s ss ih =>
    unfold ValidFrom StepValid at h_vf
    obtain ⟨⟨c, c', hc, hc', r⟩, h_vf_kr⟩ := h_vf
    let h_c_der : Derivable Φ c := h_der (mem_of_getElem?_eq_some hc)
    let h_c'_der : Derivable Φ c' := h_der (mem_of_getElem?_eq_some hc')
    rw [List.mem_cons] at hs'
    rcases hs' with rfl | hs'
    · exact Derivable.resolution h_c_der h_c'_der r
    · apply ih h_vf_kr
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact h_der hc
        · rw [List.mem_singleton] at hc
          subst hc
          exact Derivable.resolution h_c_der h_c'_der r
      · exact hs'

theorem Refutation.unsat {init : List Clause} {steps : List Step}
  (h : Refutation init steps) :
  CNF.Unsatisfiable init.toFinset := by
  unfold Refutation at h
  obtain ⟨h_vf, ⟨pre, s, ⟨h_steps, h_res⟩⟩⟩ := h
  apply Derivable.unsat
  rw [← h_res]
  apply ValidFrom.derivable h_vf
  · intro c hc
    exact Derivable.input (List.mem_toFinset.mpr hc)
  · simp_all

theorem ValidFrom.append :
  ∀ {ss ts : List Step} {known : List Clause},
    ValidFrom known ss → ValidFrom (known ++ ss.map Step.resolvent) ts →
    ValidFrom known (ss ++ ts)
  | [], _, _, _, h => by simpa using h
  | s :: ss, _, _, ⟨h_s, h_ss⟩, h => ⟨h_s, append h_ss (by simpa using h)⟩

theorem StepValid.of_mem {known : List Clause} {c c' r : Clause}
  (hc : c ∈ known) (hc' : c' ∈ known) (h : ResolutionStep c c' r) :
  ∃ s : Step, StepValid known s ∧ s.resolvent = r := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hc'
  exact ⟨⟨i, j, r⟩, ⟨c, c', hi, hj, h⟩, rfl⟩

theorem Derivable.exists_validFrom {Φ : CNF} {c : Clause} (h : Derivable Φ c) :
  ∀ {known : List Clause}, (∀ {d}, d ∈ Φ → d ∈ known) →
    ∃ steps, ValidFrom known steps ∧ c ∈ known ++ steps.map Step.resolvent := by
  induction h with intro known h_known
  | input hc => exact ⟨[], trivial, by simpa using h_known hc⟩
  | resolution _ _ hr ih ih' =>
    obtain ⟨ss, h_ss, hc⟩ := ih h_known
    obtain ⟨ts, h_ts, hc'⟩ := ih' (known := known ++ ss.map Step.resolvent)
      fun hd => List.mem_append_left _ (h_known hd)
    obtain ⟨s, h_s, rfl⟩ := StepValid.of_mem (List.mem_append_left _ hc) hc' hr
    refine ⟨ss ++ (ts ++ [s]), h_ss.append (h_ts.append ⟨h_s, trivial⟩), ?_⟩
    simp

theorem exists_refutation_of_unsat {init : List Clause}
  (h : CNF.Unsatisfiable init.toFinset) :
  ∃ steps, Refutation init steps := by
  obtain ⟨ss, h_ss, h_mem⟩ :=
    (derivable_empty_iff_unsat.mpr h).exists_validFrom (known := init) (by simp)
  obtain ⟨s, h_s, h_res⟩ :=
    StepValid.of_mem h_mem h_mem (r := ∅) ⟨⟨0, true⟩, by simp, by simp⟩
  exact ⟨ss ++ [s], h_ss.append ⟨h_s, trivial⟩, ss, s, rfl, h_res⟩

theorem unsat_iff_exists_refutation {init : List Clause} :
  CNF.Unsatisfiable init.toFinset ↔ ∃ steps, Refutation init steps :=
  ⟨exists_refutation_of_unsat, fun ⟨_, h⟩ => h.unsat⟩

end LeanZKCEC
