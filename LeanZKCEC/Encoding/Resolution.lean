import LeanZKCEC.Logic.Resolution
import LeanZKCEC.Encoding.Poly

namespace LeanZKCEC

namespace Encoding

open Polynomial

section PolyResolution

variable {F : Type*} [Field F] {enc : Literal → F}

noncomputable def cofactorPoly (enc : Literal → F) (c r : Clause) (p : Literal) : Polynomial F :=
  if p ∈ r
  then litPoly enc p * clausePoly enc (r \ c)
  else clausePoly enc ((insert p r) \ c)

theorem clausePoly_mul_cofactorPoly {c r : Clause} {p : Literal}
  (h : c ⊆ insert p r) :
  clausePoly enc c * cofactorPoly enc c r p = litPoly enc p * clausePoly enc r := by
  unfold cofactorPoly
  split_ifs with hp
  · rw [Finset.insert_eq_of_mem hp] at h
    rw [mul_left_comm, clausePoly_mul_sdiff h]
  · rw [clausePoly_mul_sdiff h, clausePoly_insert hp]

theorem cofactorPoly_monic {c r : Clause} {p : Literal} :
  (cofactorPoly enc c r p).Monic := by
  unfold cofactorPoly
  split_ifs
  · exact litPoly_monic.mul clausePoly_monic
  · exact clausePoly_monic

theorem cofactorPoly_ne_zero {c r : Clause} {p : Literal} :
  cofactorPoly enc c r p ≠ 0 :=
  cofactorPoly_monic.ne_zero

def PolyResStepWith (enc : Literal → F) (c c' r : Clause)
    (p : Literal) (q q' : Polynomial F) : Prop :=
  clausePoly enc c * q = litPoly enc p * clausePoly enc r ∧
  clausePoly enc c' * q' = litPoly enc p.neg * clausePoly enc r

def PolyResStep (enc : Literal → F) (c c' r : Clause) : Prop :=
  ∃ (p : Literal) (q q' : Polynomial F), PolyResStepWith enc c c' r p q q'

def PolyResStepEval (enc : Literal → F) (c c' r : Clause)
    (p : Literal) (q q' : Polynomial F) (χ : F) : Prop :=
  (clausePoly enc c).eval χ * q.eval χ =
    (litPoly enc p).eval χ * (clausePoly enc r).eval χ ∧
  (clausePoly enc c').eval χ * q'.eval χ =
    (litPoly enc p.neg).eval χ * (clausePoly enc r).eval χ

theorem PolyResStepWith.eval {c c' r : Clause} {p : Literal} {q q' : Polynomial F}
  (h : PolyResStepWith enc c c' r p q q') (χ : F) :
  PolyResStepEval enc c c' r p q q' χ := by
  obtain ⟨hl, hr⟩ := h
  constructor
  · have h_ev := congrArg (Polynomial.eval χ) hl
    simpa [eval_mul] using h_ev
  · have h_ev := congrArg (Polynomial.eval χ) hr
    simpa [eval_mul] using h_ev

theorem PolyResStepWith.qLeft_ne_zero {c c' r : Clause} {p : Literal} {q q' : Polynomial F}
  (h : PolyResStepWith enc c c' r p q q') :
  q ≠ 0 := by
  intro hq
  have h0 : litPoly enc p * clausePoly enc r = 0 := by
    rw [← h.1, hq, mul_zero]
  exact mul_ne_zero litPoly_ne_zero clausePoly_ne_zero h0

theorem PolyResStepWith.qRight_ne_zero {c c' r : Clause} {p : Literal} {q q' : Polynomial F}
  (h : PolyResStepWith enc c c' r p q q') :
  q' ≠ 0 := by
  intro hq'
  have h0 : litPoly enc p.neg * clausePoly enc r = 0 := by
    rw [← h.2, hq', mul_zero]
  exact mul_ne_zero litPoly_ne_zero clausePoly_ne_zero h0

theorem PolyResStepWith.natDegree_qLeft {c c' r : Clause} {p : Literal} {q q' : Polynomial F}
  (h : PolyResStepWith enc c c' r p q q') :
  c.card + q.natDegree = r.card + 1 := by
  have hdeg := congrArg Polynomial.natDegree h.1
  rw [natDegree_mul clausePoly_ne_zero h.qLeft_ne_zero,
      natDegree_mul litPoly_ne_zero clausePoly_ne_zero,
      clausePoly_natDegree, clausePoly_natDegree, litPoly_natDegree] at hdeg
  omega

theorem PolyResStepWith.natDegree_qRight {c c' r : Clause} {p : Literal} {q q' : Polynomial F}
  (h : PolyResStepWith enc c c' r p q q') :
  c'.card + q'.natDegree = r.card + 1 := by
  have hdeg := congrArg Polynomial.natDegree h.2
  rw [natDegree_mul clausePoly_ne_zero h.qRight_ne_zero,
      natDegree_mul litPoly_ne_zero clausePoly_ne_zero,
      clausePoly_natDegree, clausePoly_natDegree, litPoly_natDegree] at hdeg
  omega

theorem PolyResStepWith.sound {S : LitSet} {c c' r : Clause}
  {p : Literal} {q q' : Polynomial F}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (hc : c ⊆ S) (hc' : c' ⊆ S) (hr : r ⊆ S)
  (hp : p ∈ S) (hp_neg : p.neg ∈ S)
  (h : PolyResStepWith enc c c' r p q q') :
  ResolutionStep c c' r := by
  obtain ⟨hl, hr'⟩ := h
  use p
  constructor
  · apply subset_insert_of_clausePoly_dvd_mul_litPoly h_inj hc hr hp
    use q
    symm
    exact hl
  · apply subset_insert_of_clausePoly_dvd_mul_litPoly h_inj hc' hr hp_neg
    use q'
    symm
    exact hr'

theorem polyResStepWith_of_subset {c c' r : Clause} {p : Literal}
  (hc : c ⊆ insert p r) (hc' : c' ⊆ insert p.neg r) :
  PolyResStepWith enc c c' r p (cofactorPoly enc c r p) (cofactorPoly enc c' r p.neg) := by
  constructor
  · exact clausePoly_mul_cofactorPoly hc
  · exact clausePoly_mul_cofactorPoly hc'

theorem polyResStep_of_resolutionStep {c c' r : Clause}
  (h : ResolutionStep c c' r) :
  PolyResStep enc c c' r := by
  obtain ⟨p, hc, hc'⟩ := h
  use p, cofactorPoly enc c r p, cofactorPoly enc c' r p.neg
  exact polyResStepWith_of_subset hc hc'

structure PolyStep (F : Type*) [Semiring F] where
  left : ℕ
  right : ℕ
  resolvent : Clause
  pivot : Literal
  qLeft : Polynomial F
  qRight : Polynomial F

def PolyStep.toStep (s : PolyStep F) : Step :=
  ⟨s.left, s.right, s.resolvent⟩

def PolyStepValid (enc : Literal → F) (known : List Clause) (s : PolyStep F) : Prop :=
  ∃ c c', known[s.left]? = some c ∧ known[s.right]? = some c' ∧
          PolyResStepWith enc c c' s.resolvent s.pivot s.qLeft s.qRight

def PolyValidFrom (enc : Literal → F) : List Clause → List (PolyStep F) → Prop
  | _, [] => True
  | known, s :: ss =>
      PolyStepValid enc known s ∧ PolyValidFrom enc (known ++ [s.resolvent]) ss

def PolyRefutation (enc : Literal → F) (init : List Clause) (steps : List (PolyStep F)) : Prop :=
  PolyValidFrom enc init steps ∧
  ∃ pre s, steps = pre ++ [s] ∧ clausePoly enc s.resolvent = 1

def StepsIn (S : LitSet) (steps : List (PolyStep F)) : Prop :=
  ∀ s ∈ steps, s.resolvent ⊆ S ∧ s.pivot ∈ S ∧ s.pivot.neg ∈ S

theorem PolyStepValid.toStepValid {S : LitSet} {known : List Clause} {s : PolyStep F}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (h_known : ∀ c ∈ known, c ⊆ S)
  (h_res : s.resolvent ⊆ S) (h_piv : s.pivot ∈ S) (h_piv_neg : s.pivot.neg ∈ S)
  (h : PolyStepValid enc known s) :
  StepValid known s.toStep := by
  obtain ⟨c, c', hc, hc', h_poly⟩ := h
  refine ⟨c, c', hc, hc', ?_⟩
  apply h_poly.sound
  · exact h_inj
  · exact h_known c (mem_of_getElem?_eq_some hc)
  · exact h_known c' (mem_of_getElem?_eq_some hc')
  · exact h_res
  · exact h_piv
  · exact h_piv_neg

theorem PolyValidFrom.toValidFrom {S : LitSet} {steps : List (PolyStep F)}
  (h_inj : Set.InjOn enc (S : Set Literal)) :
  ∀ {known : List Clause},
    (∀ c ∈ known, c ⊆ S) →
    StepsIn S steps →
    PolyValidFrom enc known steps →
    ValidFrom known (steps.map PolyStep.toStep) := by
  induction steps with
  | nil =>
    intro known _ _ _
    simp [ValidFrom]
  | cons s ss ih =>
    intro known h_known h_in h_vf
    unfold PolyValidFrom at h_vf
    obtain ⟨h_step, h_rest⟩ := h_vf
    have hs_in := h_in s (List.mem_cons_self ..)
    have hss_in : StepsIn S ss := by
      intro s' hs'
      exact h_in s' (List.mem_cons_of_mem s hs')
    simp only [List.map_cons, ValidFrom]
    obtain ⟨h_res, ⟨h_piv, h_piv_neg⟩⟩ := hs_in
    constructor
    · exact h_step.toStepValid h_inj h_known h_res h_piv h_piv_neg
    · apply ih
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact h_known c hc
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact h_res
      · exact hss_in
      · exact h_rest

theorem PolyRefutation.toRefutation {S : LitSet} {init : List Clause}
  {steps : List (PolyStep F)}
  (h_inj : Set.InjOn enc (S : Set Literal))
  (h_init : ∀ c ∈ init, c ⊆ S)
  (h_steps : StepsIn S steps)
  (h_ref : PolyRefutation enc init steps) :
  Refutation init (steps.map PolyStep.toStep) := by
  obtain ⟨h_vf, pre, s, h_eq, h_one⟩ := h_ref
  constructor
  · exact h_vf.toValidFrom h_inj h_init h_steps
  · use pre.map PolyStep.toStep, s.toStep
    constructor
    · rw [h_eq, List.map_append, List.map_singleton]
    · exact clausePoly_eq_one_iff.mp h_one

theorem PolyRefutation.unsat {S : LitSet} {init : List Clause} {steps : List (PolyStep F)}
  (h_inj : Set.InjOn enc (S : Set Literal)) (h_init : ∀ c ∈ init, c ⊆ S)
  (h_steps : StepsIn S steps) (h_ref : PolyRefutation enc init steps) :
  CNF.Unsatisfiable init.toFinset :=
  (h_ref.toRefutation h_inj h_init h_steps).unsat

theorem exists_polyStep_of_stepValid {known : List Clause} {s : Step}
  (h : StepValid known s) :
  ∃ ps : PolyStep F, ps.toStep = s ∧ PolyStepValid enc known ps := by
  obtain ⟨c, c', hc, hc', p, h_sub, h_sub'⟩ := h
  let ps : PolyStep F := ⟨
    s.left, s.right,
    s.resolvent,
    p,
    cofactorPoly enc c s.resolvent p,
    cofactorPoly enc c' s.resolvent p.neg
  ⟩
  use ps
  constructor
  · simp [PolyStep.toStep, ps]
  · use c, c'
    constructor
    · exact hc
    constructor
    · exact hc'
    · exact polyResStepWith_of_subset h_sub h_sub'

theorem exists_polyValidFrom_of_step {R : Clause → Prop} {A : PolyStep F → Prop}
  (h_lift : ∀ {known : List Clause} {s : Step},
    (∀ c ∈ known, R c) → R s.resolvent → StepValid known s →
    ∃ ps : PolyStep F, ps.toStep = s ∧ A ps ∧ PolyStepValid enc known ps) :
  ∀ {steps : List Step} {known : List Clause},
    (∀ c ∈ known, R c) →
    (∀ s ∈ steps, R s.resolvent) →
    ValidFrom known steps →
    ∃ psteps : List (PolyStep F),
      psteps.map PolyStep.toStep = steps ∧
      (∀ ps ∈ psteps, A ps) ∧
      PolyValidFrom enc known psteps
  | [], _, _, _, _ => ⟨[], rfl, by simp, trivial⟩
  | s :: ss, known, h_known, h_steps, h_vf => by
    obtain ⟨h_step, h_rest⟩ := h_vf
    rw [List.forall_mem_cons] at h_steps
    obtain ⟨hs, hss⟩ := h_steps
    obtain ⟨ps, rfl, h_ps, h_ps_valid⟩ := h_lift h_known hs h_step
    have h_known' : ∀ c ∈ known ++ [ps.toStep.resolvent], R c := by
      intro c hc
      rw [List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact h_known c hc
      · exact hs
    obtain ⟨pss, h_map, h_pss, h_pss_valid⟩ :=
      exists_polyValidFrom_of_step h_lift h_known' hss h_rest
    refine ⟨ps :: pss, ?_, ?_, h_ps_valid, h_pss_valid⟩
    · rw [List.map_cons, h_map]
    · rw [List.forall_mem_cons]
      exact ⟨h_ps, h_pss⟩

theorem exists_polyValidFrom_of_validFrom {steps : List Step} :
  ∀ {known : List Clause},
    ValidFrom known steps →
    ∃ psteps : List (PolyStep F),
      psteps.map PolyStep.toStep = steps ∧ PolyValidFrom enc known psteps := by
  intro known h_vf
  obtain ⟨psteps, h_map, _, h_pvf⟩ :=
    exists_polyValidFrom_of_step (enc := enc) (F := F)
      (R := fun _ => True) (A := fun _ => True)
      (fun _ _ h => by simpa using exists_polyStep_of_stepValid h)
      (by simp) (by simp) h_vf
  exact ⟨psteps, h_map, h_pvf⟩

theorem PolyValidFrom.toPolyRefutation {init : List Clause} {steps : List Step}
  {psteps : List (PolyStep F)}
  (h_pvf : PolyValidFrom enc init psteps)
  (h_map : psteps.map PolyStep.toStep = steps)
  (h_ref : Refutation init steps) :
  PolyRefutation enc init psteps := by
  obtain ⟨_, pre, s, h_eq, h_empty⟩ := h_ref
  obtain ⟨ppre, tail, h_peq, _, h_tail⟩ := List.map_eq_append_iff.mp (h_map.trans h_eq)
  obtain ⟨ps, rfl, rfl⟩ := List.map_eq_singleton_iff.mp h_tail
  exact ⟨h_pvf, ppre, ps, h_peq, clausePoly_eq_one_iff.mpr h_empty⟩

theorem exists_polyRefutation_of_refutation {init : List Clause} {steps : List Step}
  (h_ref : Refutation init steps) :
  ∃ psteps : List (PolyStep F),
    psteps.map PolyStep.toStep = steps ∧ PolyRefutation enc init psteps := by
  obtain ⟨psteps, h_map, h_pvf⟩ := exists_polyValidFrom_of_validFrom (enc := enc) h_ref.left
  exact ⟨psteps, h_map, h_pvf.toPolyRefutation h_map h_ref⟩

end PolyResolution

end Encoding

end LeanZKCEC
