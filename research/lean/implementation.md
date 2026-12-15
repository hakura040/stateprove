# 定理と実装の対応 / Proof and implementation map

[証明一覧](README.md) · [Research guide](../../docs/research.en.md)

関連コードを調査するための索引です。Lean で定義した対象と JavaScript 実装の等価性は未証明です。
These links identify related code. No end-to-end refinement theorem is claimed.

| 定理・研究対象 / Subject | 関連コード / Related code | 保証範囲 / Scope |
|---|---|---|
| [SMT certificate](SML_SMT_Certificate.lean), [RUP](SML_Rup_Soundness.lean), [linear arithmetic](SML_Linear_Proof_Checker.lean) | [UNSAT checker](../../packages/smt/src/check-unsat.cjs) · [Replay](smt-proof-boundaries.cjs) | Accepted Lean certificates under the stated query encoding. JS translation is tested on fixtures. |
| [IC3ia bridge](SML_C_IC3ia_Lean_Bridge.lean), [timing](SML_C_BuildTimed_Split.lean) | [IC3 certificate](../../packages/dpp/src/lean/lean-ic3-certificate.cjs) | Inductive obligations and timer bounds under the encoded semantics. |
| [Houdini](SML_C_Houdini.lean), [projection](SML_C_MBP_LIA.lean), [observation pruning](SML_C_Obs_Pruning.lean) | [IC3ia](../../packages/core/src/ic3ia.cjs) | Candidate preservation, integer projection and query reuse under each theorem's hypotheses. |
| [Parallel certificates](ParallelCertificate.lean), [composition](SML_Compositional_Reachability.lean) | [Parallel checker](../../packages/core/src/check-parallel.cjs) | Closure, replay and simulation assumptions. Deadlock preservation needs a separate premise. |
| [Orbits](SML_Orbit_Quotient.lean), [counters](SML_Multi_Counter_Abstraction.lean), [cutoffs](SML_Parameterized_Cutoff_Theorem.lean) | [Reductions](../../packages/core/src/parallel-reductions.cjs) | Symmetry and abstraction depend on the model. No general cutoff follows. |
| [Binary64](SML_Binary64_vs_Reals.lean), [equality](SML_Real_Equality.lean) | [Numeric experiments](../../benchmarks/numeric/) | Examples of rounding divergence and conditions for equality. |
| [Gap order](SML_B_Gap_Order.lean), [size](SML_B_Prune_Size.lean), [anchors](SML_B_Prune_Anchor.lean), [cycles](SML_Transition_Open_Problem_Fragments.lean), [verification](SML_Five_Verification_Theorems.lean) | Research models | Standalone results. No direct implementation correspondence asserted. |
