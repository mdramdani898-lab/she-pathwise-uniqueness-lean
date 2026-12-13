# Third-party code

## Adapted code under the MIT License

[SBM-Nonuniqueness-Lean](https://github.com/zhenyao-sun/SBM-Nonuniqueness-Lean/tree/6ba7a902bfa220028bbb2840abdd04bd0e100e81), commit `6ba7a902bfa220028bbb2840abdd04bd0e100e81`, copyright (c) 2026 Zhenyao_Sun. The following files identify the corresponding upstream sections and retain the full copyright and MIT permission and warranty notices.

- [SheTheorem/ConvolutionEnergy.lean](SheTheorem/ConvolutionEnergy.lean)
- [SheTheorem/HeatDerivatives.lean](SheTheorem/HeatDerivatives.lean)
- [SheTheorem/HeatKernel.lean](SheTheorem/HeatKernel.lean)
- [SheTheorem/IntegralLocality.lean](SheTheorem/IntegralLocality.lean)
- [SheTheorem/StoppedField.lean](SheTheorem/StoppedField.lean)
- [SheTheorem/StoppingConsistency.lean](SheTheorem/StoppingConsistency.lean)
- [SheTheorem/WalshEnergy.lean](SheTheorem/WalshEnergy.lean)
- [SheTheorem/WalshMaximal.lean](SheTheorem/WalshMaximal.lean)
- [SheTheorem/WeakExistence/PicardVersion.lean](SheTheorem/WeakExistence/PicardVersion.lean)

## Atlas probability modules under Apache 2.0

[Atlas](https://github.com/facebookresearch/atlas-lean/tree/5cf485caafa7e15346bbd096a9e81dccd67aeee9), copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. The [upstream license including the introductory notice](SheTheorem/Vendor/Atlas/LICENSE) and [original blob IDs and modifications](SheTheorem/Vendor/Atlas/README.md) accompany the sources. Quantile is relocated unchanged. SkorokhodRepresentation uses the local Quantile import and records that modification in its header.

## Separately obtained dependencies

The [Lake manifest](lake-manifest.json) pins dependencies by revision. The dependencies themselves are excluded from this source archive. The root licenses at those revisions are Apache 2.0 for mathlib, plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq and batteries, and MIT for Cli. Consult each distribution for its own notices. Lean, Lake and the checkout action are also obtained separately.

These notices apply to their respective components. The [Apache License 2.0](LICENSE) applies to original project contributions.
