# LeanZKCEC

A [Lean](https://lean-lang.org/) formalization of *Proving Circuit Functional Equivalence in Zero Knowledge* by Sirui Shen, Zunchen Huang, and Chenglu Jin (CCS '26, [arXiv:2601.11173](https://arxiv.org/abs/2601.11173)).

The paper proposes *ZK-CEC*, a protocol in which an IP vendor (the prover) convinces a buyer (the verifier) that a secret circuit implementation is functionally equivalent to a public specification, without revealing the implementation. The core idea is to split the miter formula into a public part $\Phi_\text{pub}$ and a secret part $\Phi_\text{sec}$, and to use four sub-protocols $P_1$ – $P_4$ to ensure that proving UNSAT of a partially secret formula remains sound.

The goal of this project is to machine-check the logical and algebraic part of that argument: propositional logic and circuit semantics, the soundness of the blueprint, the polynomial encoding, and an idealized model of the protocol. The cryptographic layer, including the zero-knowledge property, is not formalized; see [Scope](#scope).

## Status

| Module | Content |
| --- | --- |
| `Logic` | Propositional logic, resolution (sound and refutation-complete), circuits, truth-table netlists, Tseitin encoding, miter |
| `Blueprint` | Lemma 4.1, soundness of secret formula property checking, counterexample without totality |
| `Encoding` | Polynomial encoding of literals and clauses, resolution as polynomial constraints, Schwartz–Zippel |
| `Protocol` | Completeness and soundness of $P_2$, $P_3$ (baseline & enhanced), $P_4$, and their end-to-end compositions, in an idealized model |

Everything listed above is fully proved: there is no `sorry`, and only the standard axioms `propext`, `Classical.choice`, and `Quot.sound` are used.

The *baseline* protocol follows the structure of the paper. The *enhanced* protocol is an addition of this project: it replaces $P_3$ and $P_4$ with a check that the secret formula encodes an acyclic netlist, which guarantees totality.

## Main Results

| Result | Theorem |
| --- | --- |
| The miter is unsatisfiable iff the two circuits are equivalent | `Miter.miter_correct` |
| Under `Total`, passing the blueprint checks implies that $\Phi_\text{sec}$ implements the specification | `Blueprint.sound_of_checks` |
| Without `Total`, the blueprint checks are not sufficient | `Blueprint.Counterexample.checks_not_sufficient` |
| A set of clauses is unsatisfiable iff it has a resolution refutation | `unsat_iff_exists_refutation` |
| Baseline: completeness | `Protocol.zkcecBaseline_complete` |
| Baseline: soundness, assuming `Total` or that $\Phi_\text{sec}$ is the Tseitin encoding of a circuit | `Protocol.zkcecBaseline_sound_of_total`, `Protocol.zkcecBaseline_sound_tseitin` |
| Enhanced: soundness without assuming `Total` | `Protocol.zkcecEnhanced_sound` |
| Enhanced: completeness and soundness for gate-level circuits | `Protocol.zkcecEnhanced_complete_circuit`, `Protocol.zkcecEnhanced_sound_circuit` |
| Enhanced: for equivalent, compatible circuits there are concrete parameters with acceptance probability 1 and arbitrarily small soundness error | `Protocol.exists_params_zkcecEnhanced_complete` |

Completeness means acceptance with probability 1. Soundness means that the acceptance probability is at most $d / \lvert\mathbb{F}\rvert$, where $d$ is the public degree bound. Soundness assumes a well-formed public interface (`Miter.Interface.WellFormed`). All completeness theorems except the last take a refutation and sufficient domain and degree bounds as hypotheses; the last one constructs them.

## Scope

### Idealized in the model

- **Commitments and $\mathcal{F}_\text{ZK}$.** A transcript is fixed before a single uniform challenge $\chi \in \mathbb{F}$ is drawn, and the verifier's checks are evaluated on it directly. Secret clauses, resolvents, and gates are well-formed objects (`Clause`, `TTGate`) rather than arbitrary committed polynomials. Degree bounds and membership in the literal domain are checked as plain predicates.
- **$P_1$.** The public clauses are a parameter that is assumed to equal $\Phi_\text{pub}$ (`Params.pubClauses_eq`). The protocol that opens and checks their commitments is not modeled.
- **ZK-ROM.** Reading a clause during $P_2$ is a direct list lookup.
- **Literal encoding.** The proofs only need an encoding that is injective on the literal domain. The paper's keyed-hash encoding is not modeled; the concrete instance `Params.ofVars` encodes literals as distinct elements of a prime field.
- **$P_3$ and $P_4$.** The baseline checks consistency and isolation through Bézout identities, whereas the paper compares literal pairs and proves that evaluations are nonzero. The properties established are the same: satisfiability and isolation of $\Phi_\text{sec}$.

### Not formalized

- The zero-knowledge property: there is no simulator and no model of leakage.
- The cryptographic components: VOLE and IT-MACs, the instantiation of ZK-ROM, and the PRF assumption.
- The extensions in Sec. 5.8 – 5.9 of the paper.
- The implementation and evaluation: there is no executable proof checker, DIMACS parser, or benchmark.

## Building

```bash
lake exe cache get
lake build
```

## Table of Contents

Section and figure numbers refer to version 3 of the arXiv paper. A dash marks content that is not in the paper.

| File | Paper | Content |
| --- | --- | --- |
| [`Basic.lean`](/LeanZKCEC/Logic/Basic.lean) | Sec. 3.1 | Variables, literals, clauses, CNF, assignments, satisfiability |
| [`Vars.lean`](/LeanZKCEC/Logic/Vars.lean) | Sec. 3.1, 4.2 | Variable sets, locality of satisfaction, assignment gluing, projected satisfiability, literal sets as partial assignments, fresh variables |
| [`Resolution.lean`](/LeanZKCEC/Logic/Resolution.lean) | Sec. 3.1, 3.5 | Resolution with weakening, derivability, index-based refutation proofs, their soundness and refutation completeness |
| [`TruthTable.lean`](/LeanZKCEC/Logic/TruthTable.lean) | — | General $k$-ary truth-table gates (`TTGate`), truth-table CNF encoding, acyclic well-formedness, and totality |
| [`Circuit.lean`](/LeanZKCEC/Logic/Circuit.lean) | Sec. 3.2 | Gate-level netlists (NOT/AND/OR/XOR) and their translation to truth-table gates, evaluation, well-formedness, consistent assignments |
| [`Tseitin.lean`](/LeanZKCEC/Logic/Tseitin.lean) | Sec. 3.2, Fig. 2 | Per-gate Tseitin clauses and the whole-circuit encoding |
| [`Miter.lean`](/LeanZKCEC/Logic/Miter.lean) | Sec. 3.2, 5.1, Fig. 1 | CNF-level miter, split into $\Phi_\text{pub}$ and $\Phi_\text{sec}$ as in the paper |
| [`Projection.lean`](/LeanZKCEC/Blueprint/Projection.lean) | Sec. 4.2 | Disjointness of projected model sets and Lemma 4.1 |
| [`Soundness.lean`](/LeanZKCEC/Blueprint/Soundness.lean) | Sec. 4.2 | Soundness and completeness of the blueprint checks (`Checks`, `Total`, `Implements`, Tseitin instantiation) |
| [`Counterexample.lean`](/LeanZKCEC/Blueprint/Counterexample.lean) | — | Formal counterexample showing `Checks` ($P_2$ – $P_4$) without `Total` does not imply `Implements` |
| [`Counterexample_bf.lean`](/LeanZKCEC/Blueprint/Counterexample_bf.lean) | — | Brute-force `#eval` tables for the counterexample; not imported by the library root |
| [`Poly.lean`](/LeanZKCEC/Encoding/Poly.lean) | Sec. 3.5, 5.2 | Literal and clause polynomial encodings (`litPoly`, `clausePoly`), roots, divisibility, subset/equality/coprimality equivalences |
| [`Resolution.lean`](/LeanZKCEC/Encoding/Resolution.lean) | Sec. 3.5, 5.4 | Polynomial constraints for resolution steps (`PolyResStepWith`), degree bounds, soundness & completeness of polynomial refutations |
| [`Checks.lean`](/LeanZKCEC/Encoding/Checks.lean) | Sec. 5.5, 5.6 | Polynomial encodings of $P_3$ (satisfiability via hitting set & consistency) and $P_4$ (variable isolation via evaluation & coprimality) |
| [`SchwartzZippel.lean`](/LeanZKCEC/Encoding/SchwartzZippel.lean) | Sec. 3.4 | Univariate Schwartz–Zippel lemma, uniform probability & union bounds, batch identity testing, and resolution step error bound |
| [`Ideal.lean`](/LeanZKCEC/Protocol/Ideal.lean) | Sec. 3.3, 3.4 | Public protocol parameters (`Params`) with a concrete instance over prime fields, probability helpers, Bézout coprimality checks & degree reduction, extraction of identities from acceptance probability |
| [`P2.lean`](/LeanZKCEC/Protocol/P2.lean) | Sec. 5.4, Fig. 9 | Completeness and soundness of $P_2$ (resolution proof checking) |
| [`P3Baseline.lean`](/LeanZKCEC/Protocol/P3Baseline.lean) | Sec. 5.5 | Completeness and soundness of baseline $P_3$ (satisfiability via Bézout consistency and per-clause hitting checks) |
| [`P3Enhanced.lean`](/LeanZKCEC/Protocol/P3Enhanced.lean) | — | Completeness and soundness of enhanced $P_3$ (acyclic truth-table netlist and one batched Bézout isolation check, replacing baseline $P_3$ and $P_4$) |
| [`P4.lean`](/LeanZKCEC/Protocol/P4.lean) | Sec. 5.6 | Completeness and soundness of $P_4$ (variable isolation via per-clause Bézout checks) |
| [`ZKCECBaseline.lean`](/LeanZKCEC/Protocol/ZKCECBaseline.lean) | Sec. 5.7 | End-to-end baseline ($P_2 + P_3 + P_4$, with $P_1$ idealized): completeness, `Checks` and partial soundness, and soundness under `Total` / Tseitin |
| [`ZKCECEnhanced.lean`](/LeanZKCEC/Protocol/ZKCECEnhanced.lean) | — | End-to-end enhanced protocol ($P_2$ + enhanced $P_3$, with $P_1$ idealized): completeness, soundness without assuming `Total`, and both for gate-level circuits |

## References

- S. Shen, Z. Huang, C. Jin. *Proving Circuit Functional Equivalence in Zero Knowledge*. CCS '26. [arXiv:2601.11173](https://arxiv.org/abs/2601.11173)
- N. Luo, T. Antonopoulos, W. R. Harris, R. Piskac, E. Tromer, X. Wang. *Proving UNSAT in Zero Knowledge*. CCS '22. [doi: 10.1145/3548606.3559373](https://doi.org/10.1145/3548606.3559373)
- The authors' implementation: [NomadShen/ZKCEC](https://github.com/NomadShen/ZKCEC); benchmarks and proof-generation scripts: [NomadShen/CNF-GEN](https://github.com/NomadShen/CNF-GEN)
