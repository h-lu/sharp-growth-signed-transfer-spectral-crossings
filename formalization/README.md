# Lean formalization — principal statements

This project formalizes the **39 selected principal Lean declarations** mapped to the original paper, *Sharp growth bounds and signed transfer at spectral crossings*, at its [unchanged published revision](https://github.com/h-lu/sharp-growth-signed-transfer-spectral-crossings/tree/1e1fe21dcd6e6a4f086b28b734f6028be13790b1).

## Verification

[![Lean formal verification](https://github.com/h-lu/sharp-growth-signed-transfer-spectral-crossings/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/sharp-growth-signed-transfer-spectral-crossings/actions/workflows/lean.yml)

The official independent verification workflow covers the 39 principal names, partitioned into 12 configurations. Its reports document the exact source revision, protected Comparator and independent checkers. The CI status is shown by the dynamic badge; registry acceptance is separate.

[STATEMENT-MAP.tsv](STATEMENT-MAP.tsv) links each statement to the paper and its exact proof owner. [Challenge.lean](Challenge.lean) preserves the modular frozen principal statement inventory as a reference. The standalone entries in [Review/](Review/) contain only statement definitions and intentional theorem placeholders; their selected statements preserve the exact original types. Original definition module boundaries are reproduced by resetting only Lean’s local auxiliary-lemma elaboration cache before each corresponding source section. This avoids cross-module automatic proof-name reuse when placing the unchanged definition text in a single independent Challenge. The operation does not add axioms, change theorem statements, edit proofs, or modify the comparator or sandbox. The [Groups/](Groups/) entry modules import the actual proof owners without importing these Challenges. [Crossing/](Crossing/) and [Proofs/](Proofs/) reproduce the frozen definitions and proof sources; the complete principal proof entry is [Solution.lean](Solution.lean). Supporting lemmas required by the principal proofs are included, but the verification scope is the 39 listed principal declarations only. No claim of completing every possible auxiliary obligation or formalizing the entire article is made.

The project uses Lean 4.36.0 and pinned Mathlib, with its original dependency lock. The three allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`. To reproduce a group locally, from this directory with the supported toolchain and sandbox prerequisites:

```sh
lake build Groups.GrowthEvolution
lake comparator --config comparators/GrowthEvolution.json
```

Use the normal protected toolchain; the official workflow is the independent evidence path. Do not disable the sandbox. The 12 official groups are:

| Group | Principal Lean declarations |
|---|---|
| GrowthEvolution | `Crossing.fundamentalMatrix`, `Crossing.growthUpper`, `Crossing.growthLower` |
| GrowthExpansion | `Crossing.expansion`, `Crossing.diskAndTruncation`, `Crossing.degreeNecessary` |
| GrowthSharp | `Crossing.sharpAdvance`, `Crossing.exceptionalMultiplicity`, `Crossing.polynomialBackground` |
| GrowthRates | `Crossing.finiteSharp`, `Crossing.gevreySharp`, `Crossing.modulusGrowth` |
| Return | `Crossing.observationBound`, `Crossing.levelBracket`, `Crossing.levelFromExpansion`, `Crossing.transverseHit`, `Crossing.higherContact` |
| TerminalFrames | `Crossing.exactBlocks`, `Crossing.projectRows`, `Crossing.terminalRecovery` |
| TerminalQuadrature | `Crossing.integratedGaps`, `Crossing.pairQuadrature`, `Crossing.recoveryMargins` |
| TerminalReturns | `Crossing.exactRowReturn`, `Crossing.truncatedRowReturn`, `Crossing.recoveryFromAttainment` |
| PassageConnection | `Crossing.weightedConnection`, `Crossing.passageApproximation`, `Crossing.positiveCouplings` |
| PassageAttained | `Crossing.attainedVolumes`, `Crossing.passageReturns` |
| PassageLimits | `Crossing.fixedCancellation`, `Crossing.manyGroups`, `Crossing.fixedDriftLimits` |
| Examples | `Crossing.shearRealization`, `Crossing.shearEarly`, `Crossing.shearTwoSigns`, `Crossing.shearEndpoint`, `Crossing.pulseReturn` |

See [NOTICE](NOTICE) and [the license scope](../LICENSE-SCOPE.md) for attribution and third-party terms.
