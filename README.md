# Pathwise uniqueness for the stochastic heat equation in Lean

This Lean 4 project formalizes Theorem 1.2 of Pei-Sen Li, Jie Xiong and Xu Yang, [*Pathwise uniqueness for the stochastic heat equation with a 3/4-Hölder diffusion coefficient*](https://arxiv.org/abs/2611.26544v1). The author names in this citation refer to the paper.

[Main theorem](SheTheorem/Strong/Main.lean#L53-L56) · [Expanded statement and endpoint check](Tests/Theorem12.lean#L7-L43) · [Axiom audit](Tests/Theorem12.lean#L86-L140)

## What Lean checks

On the real line, the equation driven by space-time white noise is

$$
\partial_t u = \tfrac12 \partial_{xx} u + b(t,x,u) + \sigma(t,x,u)\dot W.
$$

Fix a probability space with a complete, right-continuous filtration and compatible [white noise](SheTheorem/WhiteNoise.lean). Take any deterministic initial function in [CTem](SheTheorem/CTem.lean), the continuous real functions bounded after multiplication by $e^{-\lambda |x|}$ for every $\lambda>0$. Both coefficients are jointly Borel and may have either sign.

[Condition (H)](SheTheorem/Coefficients.lean#L13-L33) fixes one exponent $\gamma\in[3/4,1]$, **including the critical value 3/4**. On each finite time horizon there are uniform constants for linear growth in the state and a Lipschitz drift. Only for $|z-w|\leq 1$ is the following diffusion bound required.

$$
|\sigma(t,x,z)-\sigma(t,x,w)|\le K e^{a|x|}(1+|z|+|w|)^m |z-w|^\gamma.
$$

The exported declaration is `SheTheorem.theorem_1_2`.

```lean
theorem theorem_1_2 (W : WhiteNoise P F) (hb : BorelCoefficients b σ)
    (h : ConditionH b σ) (f : CTem) :
    StrongExistence W b σ f ∧ PathwiseUnique W b σ f
```

1. **Strong existence.** On the given space there is a solution adapted to the completed, right-continuous natural filtration of the prescribed noise.
2. **Pathwise uniqueness.** Any two weak solutions on that filtered space with this noise and initial function agree almost surely simultaneously for all times and spatial points.

The [solution definitions](SheTheorem/Solution.lean#L52-L89) use predictable fields, almost surely continuous paths in CTem and a tested equation with a local stochastic integral. For each fixed smooth compactly supported test, the identity holds on one full-measure event for all times. The main declaration does not separately assert the joint-law consequence discussed after Theorem 1.2 in the [paper](https://arxiv.org/html/2611.26544v1). The separate OMA attachment named `main` has not been verified here. This check covers only the Lean sources in this distribution.

## Reproduce the check

Use a fresh extraction or checkout with Git and Lean 4.36.0 available through [elan](https://github.com/leanprover/elan) or directly on PATH. Run from the directory containing `lakefile.toml` on Linux. The first build needs network access for dependencies unless the exact locked dependencies are already present.

```bash
sha256sum --check --strict SHA256SUMS
export LEAN_NUM_THREADS=3 LAKE_ARTIFACT_CACHE=false
lean --version
lake --version
lake build
lake env lean Tests/Theorem12.lean
```

Keep [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json) unchanged. The manifest pins mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and eight other dependencies. Building mathlib from source can take substantially longer than the project itself. Where available, `lake exe cache get` before the build can fetch mathlib's dependency cache. The Lake package name and version are retained for reproducibility. They are independent of the repository name and release tag.

The independent test imports [SheTheorem](SheTheorem.lean), checks the expanded hypotheses and both conclusions, and exercises the endpoint with the actual weak equation. It prints the main theorem's axioms and recursively checks 41 declarations using `Lean.collectAxioms`. Any axiom outside the exact allowlist `propext`, `Classical.choice`, `Quot.sound` makes the check fail. Expected output includes

```text
'SheTheorem.theorem_1_2' depends on axioms: [propext, Classical.choice, Quot.sound]
Audited 41 declarations, 3 distinct axioms: [Quot.sound, Classical.choice, propext]
```

The [manual verification workflow](.github/workflows/verify.yml) performs the same build and audit. [SHA256SUMS](SHA256SUMS) lists every distribution file except itself. Check the archive digest separately against a trusted copy.

## License and attribution

Original code and documentation are licensed under the [Apache License 2.0](LICENSE). [Third-party notices](THIRD_PARTY.md) identify adapted MIT code and vendored Apache 2.0 modules. Their respective copyright notices and terms remain in force.
