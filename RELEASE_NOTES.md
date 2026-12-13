# v1.0.0 · Pathwise uniqueness for the stochastic heat equation

This release formalizes Theorem 1.2 of [Li, Xiong and Yang, arXiv:2611.26544v1](https://arxiv.org/abs/2611.26544v1). It covers strong existence on the prescribed noise space and pathwise uniqueness for deterministic tempered continuous initial data under (H), including the critical exponent 3/4.

- [Read the Lean declaration](SheTheorem/Strong/Main.lean#L53-L56) and [check its expanded quantifiers](Tests/Theorem12.lean#L7-L43).
- [Build and audit locally](README.md#reproduce-the-check) with Lean and mathlib 4.36.0. The test checks 41 declarations against the three permitted axioms.
- [Review third-party notices](THIRD_PARTY.md). Dependencies and compiled outputs are excluded.

The separate OMA attachment `main` is outside this verification. No standalone joint-law uniqueness theorem is claimed here.

Original code and documentation are licensed under the [Apache License 2.0](LICENSE). Third-party components retain their respective terms.
