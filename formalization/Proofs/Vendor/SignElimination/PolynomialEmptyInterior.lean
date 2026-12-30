/-
OpenAI Math, commit 231fff3d84657fd4e36282e32c099d048bbe6b68
lean/OAI/Analysis/SymmetricDomains/PolynomialEmptyInterior.lean
Apache License 2.0, see licenses/OpenAI-Math-APACHE-2.0.txt.
Port to Lean 4.36.0 with public modules and local dependency paths.
Unrelated geometry imports removed. See PROVENANCE.md for local edits.
Only the PolynomialSignSet predicate is retained in this file.
-/
module

public import Mathlib

@[expose] public section

namespace OAI

noncomputable section

open Set Metric Complex
open scoped Topology
open scoped BigOperators NNReal ENNReal Topology
open Set Filter
open scoped Topology ContDiff
open Filter
open scoped BigOperators Topology ContDiff
open Set Filter MeasureTheory
open scoped Topology
open Set Filter
open Set Metric
open scoped Topology
open Set Filter Metric
open scoped Topology
open Set Filter
open scoped Topology
open Set Filter
open scoped Topology
open Set Filter Metric
open scoped BigOperators NNReal ENNReal Topology
open Set Filter
namespace Release061
open Set Filter Topology

inductive PolynomialSignSet {X ι : Type*} (c : X → ι → ℝ) : Set X → Prop
  | zero (p : MvPolynomial ι ℝ) : PolynomialSignSet c {x | MvPolynomial.eval (c x) p = 0}
  | positive (p : MvPolynomial ι ℝ) : PolynomialSignSet c {x | 0 < MvPolynomial.eval (c x) p}
  | compl {S : Set X} : PolynomialSignSet c S → PolynomialSignSet c Sᶜ
  | union {S T : Set X} : PolynomialSignSet c S → PolynomialSignSet c T → PolynomialSignSet c (S ∪ T)

end Release061

end

end OAI
