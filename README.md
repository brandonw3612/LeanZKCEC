# LeanZKCEC

A [Lean](https://lean-lang.org/) formalization of *Proving Circuit Functional Equivalence in Zero Knowledge* by Sirui Shen, Zunchen Huang, and Chenglu Jin (CCS '26, [arXiv:2601.11173](https://arxiv.org/abs/2601.11173)).

The paper proposes *ZK-CEC*, a protocol in which an IP vendor (the prover) convinces a buyer (the verifier) that a secret circuit implementation is functionally equivalent to a public specification, without revealing the implementation. The core idea is to split the miter formula into a public part $\Phi_\text{pub}$ and a secret part $\Phi_\text{sec}$, and to use four sub-protocols $P_1$ – $P_4$ to ensure that proving UNSAT of a partially secret formula remains sound.

The goal of this project is to machine-check that argument, starting from propositional logic and circuit semantics, through the soundness of the blueprint, up to the polynomial encoding and the protocol layer.

## Status

| Module | Content | Status |
| --- | --- | --- |
| `Logic` | Propositional logic, resolution, circuits, Tseitin encoding, miter | Completed |
| `Blueprint` | Lemma 4.1, soundness of secret formula property checking, totality counterexample | Completed |
| `Encoding` | Polynomial encoding of clauses and literals, resolution as polynomial constraints, Schwartz–Zippel | Completed |
| `Protocol` | Completeness and soundness of $P_1$ – $P_4$, enhanced $P_3$, and $\Pi_\text{ZK-CEC}$ (baseline & enhanced) in the ideal model | Completed |
| `Crypto` | VOLE IT-MAC binding, PRF assumption | (optional) |
| `Exec` | Executable checker, DIMACS parsing, benchmarks | (optional) |

## Table of Contents

| File | Paper | Content |
| --- | --- | --- |
| [`Basic.lean`](/LeanZKCEC/Logic/Basic.lean) | Sec. 3.1 | Variables, literals, clauses, CNF, assignments, satisfiability |
| [`Vars.lean`](/LeanZKCEC/Logic/Vars.lean) | Sec. 3.1, 4.2 | Variable sets, locality of satisfaction, assignment gluing, projected satisfiability, literal sets as partial assignments, fresh variables |
| [`Resolution.lean`](/LeanZKCEC/Logic/Resolution.lean) | Sec. 3.1, 3.5, Fig. 9 | Resolution with weakening, derivability, index-based refutation proofs, their soundness and refutation completeness |
| [`Circuit.lean`](/LeanZKCEC/Logic/Circuit.lean) | Sec. 3.2 | Gate-level netlists (NOT/AND/OR/XOR), evaluation, well-formedness, consistent assignments |
| [`Tseitin.lean`](/LeanZKCEC/Logic/Tseitin.lean) | Sec. 3.2, Fig. 2 | Per-gate Tseitin clauses and the whole-circuit encoding |
| [`TruthTable.lean`](/LeanZKCEC/Logic/TruthTable.lean) | — | General $k$-ary truth-table gates (`TTGate`), truth-table CNF encoding, DAG well-formedness, totality, and wire bounds |
| [`Miter.lean`](/LeanZKCEC/Logic/Miter.lean) | Sec. 3.2, Fig. 1 | CNF-level miter, split into $\Phi_\text{pub}$ and $\Phi_\text{sec}$ as in the paper |
| [`Projection.lean`](/LeanZKCEC/Blueprint/Projection.lean) | Sec. 4.2 | Disjointness of projected model sets and Lemma 4.1 |
| [`Soundness.lean`](/LeanZKCEC/Blueprint/Soundness.lean) | Sec. 4.2 | Soundness and completeness of the blueprint checks (`Checks`, `Total`, `Implements`, Tseitin instantiation) |
| [`Counterexample.lean`](/LeanZKCEC/Blueprint/Counterexample.lean) | — | Formal counterexample showing `Checks` ($P_2$–$P_4$) without `Total` does not imply `Implements` |
| [`Poly.lean`](/LeanZKCEC/Encoding/Poly.lean) | Sec. 3.5 | Literal and clause polynomial encodings (`litPoly`, `clausePoly`), roots, divisibility, subset/equality/coprimality equivalences |
| [`Resolution.lean`](/LeanZKCEC/Encoding/Resolution.lean) | Sec. 3.5, Fig. 9 | Polynomial constraints for resolution steps (`PolyResStepWith`), degree bounds, soundness & completeness of polynomial refutations |
| [`Checks.lean`](/LeanZKCEC/Encoding/Checks.lean) | Sec. 4.3, 5 | Polynomial encodings of $P_3$ (SAT via hitting set & consistency) and $P_4$ (variable isolation via evaluation & coprimality) |
| [`SchwartzZippel.lean`](/LeanZKCEC/Encoding/SchwartzZippel.lean) | Sec. 3.5 | Univariate Schwartz–Zippel lemma, uniform probability & union bounds, batch PIT, and resolution step error bound |
| [`Ideal.lean`](/LeanZKCEC/Protocol/Ideal.lean) | Sec. 3.3 | Public protocol parameters in the $\mathcal{F}_\text{ZK}$-hybrid model with a concrete instance over prime fields, probability helpers, Bézout coprimality checks & degree reduction |
| [`P2.lean`](/LeanZKCEC/Protocol/P2.lean) | Sec. 3.5, 5 | Completeness and soundness of $P_2$ (ZK-UNSAT polynomial resolution proof checking) |
| [`P3Baseline.lean`](/LeanZKCEC/Protocol/P3Baseline.lean) | Sec. 4.3, 5 | Completeness and soundness of baseline $P_3$ (SAT via Bézout consistency and per-clause polynomial hitting checks) |
| [`P3Enhanced.lean`](/LeanZKCEC/Protocol/P3Enhanced.lean) | — | Completeness and soundness of enhanced $P_3$ (truth-table DAG well-formedness + single batched Bézout output-wire isolation, replacing baseline $P_3$ and $P_4$) |
| [`P4.lean`](/LeanZKCEC/Protocol/P4.lean) | Sec. 4.3, 5 | Completeness and soundness of $P_4$ (variable isolation via per-clause Bézout checks) |
| [`ZKCECBaseline.lean`](/LeanZKCEC/Protocol/ZKCECBaseline.lean) | Sec. 5 | End-to-end baseline $\Pi_\text{ZK-CEC}$ ($P_1 + P_2 + P_{3,\text{baseline}} + P_4$): completeness, `Checks`/partial soundness, and `Implements` soundness under `Total` / Tseitin |
| [`ZKCECEnhanced.lean`](/LeanZKCEC/Protocol/ZKCECEnhanced.lean) | — | End-to-end enhanced $\Pi_\text{ZK-CEC}$ ($P_1 + P_2 + P_{3,\text{enhanced}}$): completeness and unconditional `Implements` soundness without `Total` or $P_4$, both instantiated for gate-level circuits |

## References

- S. Shen, Z. Huang, C. Jin. *Proving Circuit Functional Equivalence in Zero Knowledge*. CCS '26. [arXiv:2601.11173](https://arxiv.org/abs/2601.11173)
- N. Luo, T. Antonopoulos, W. R. Harris, R. Piskac, E. Tromer, X. Wang. *Proving UNSAT in Zero Knowledge*. CCS '22. [doi: 10.1145/3548606.3559373](https://doi.org/10.1145/3548606.3559373)
- The authors' implementation: [NomadShen/ZKCEC](https://github.com/NomadShen/ZKCEC); benchmarks and proof-generation scripts: [NomadShen/CNF-GEN](https://github.com/NomadShen/CNF-GEN)