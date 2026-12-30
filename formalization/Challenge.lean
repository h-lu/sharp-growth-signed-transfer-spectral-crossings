module

public import Crossing.Recovery
public import Crossing.Cancellation
public import Crossing.Examples
public import Crossing.Limits

/-! Challenge — statement stage only. Every theorem body is an intentional proof hole.
The independent Solution module declares the very same names in its own environment. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

/-- (1.1), including backward evolution and the integrable-coefficient interpretation. -/
theorem fundamentalMatrix (n : ℕ) (a b ε : ℝ) (A : Path n)
    (hab : a ≤ b) (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) :
    fundamental A ε a b := by sorry

/-- Theorem 1.1, upper bound, perturbations and the top equality.
The path is quantified inside the small-parameter quantifier. -/
theorem growthUpper (n m : ℕ) (s M L ρ : ℝ) (h : parameters n m s M L ρ) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        fundamental A ε a b ∧ upper A ε a b C (scale m s ε) ∧
        perturbed A m ε a b C (scale m s ε) ∧ topDegree A ε a b := by sorry

/-- Theorem 1.1, all proper degrees including the simple-spectrum regime. -/
theorem growthLower (n m : ℕ) (s : ℝ) (hn : 2 ≤ n) (hm : m ∈ Icc 1 n)
    (hs : s ∈ Ioc 0 2) :
    (∀ j ∈ Ico 1 n, lowerFamily n m j s) ∧ (n = m → jointFamily m s) := by sorry

/-- Construction 2.1, Taylor coefficients and ordered integral recurrence. -/
theorem expansion (n : ℕ) (a b ε : ℝ) (A : Path n) (P : Mesh) (he : 0 < ε)
    (hP : P.onInterval a b) (hA : ContinuousOn A (Icc a b)) :
    (∀ ζ : ℂ, fundamental (interp A (background P A) ζ) ε a b) ∧
    degrees n (fun j => intervalPairs a b (ordered P A ε j)) := by sorry

/-- Theorem 2.2 and Corollary 2.3. A single mesh selector works for all K,
including the longer relative truncation. -/
theorem diskAndTruncation (n m : ℕ) (s M L ρ : ℝ) (h : parameters n m s M L ρ) :
    ∃ (C c₀ : ℝ) (P : ℝ → ℝ → ℝ → Path n → Mesh), 0 < C ∧ 0 < c₀ ∧
      (nearZero fun ε => ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        let d := scale m s ε
        let mesh := P ε a b A
        mesh.onInterval a b ∧ mesh.budget m L C d ε ∧ 2 ≤ c₀/d ∧
        diskBounds mesh A m ε a b C c₀ d) ∧
      ∀ K > (0 : ℝ), ∃ Cₖ > (0 : ℝ), nearZero fun ε =>
        ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
          degreesBound (P ε a b A) A ε a b K Cₖ (scale m s ε) := by sorry

/-- Proposition 2.4, necessary degree for every allowed shrinking mesh family. -/
theorem degreeNecessary (m : ℕ) (s K B : ℝ) (hm : 2 ≤ m) (hs : s ∈ Ioc 0 2)
    (hK : 0 < K) (hB : 0 < B) :
    ∃ c > (0 : ℝ), ∀ P : ℝ → Mesh,
      (nearZero fun ε => (P ε).onInterval 0 1 ∧ (↑(P ε).cells : ℝ) ≤ B*scale m s ε/ε) →
      (∀ δ > (0 : ℝ), nearZero fun ε => (P ε).fine δ) →
      nearZero fun ε => ∀ N : ℕ,
        tailError (P ε) (fun x => x • (1 : Mat m)) ε 1 N 1 0 ≤ Real.exp (-K/ε) →
        c / (ε * Real.log (1/ε)) ≤ (N : ℝ) := by sorry

/-- Theorem 4.1, one family, all degrees, both first zeros and their separation. -/
theorem sharpAdvance (m : ℕ) (s : ℝ) (hm : 2 ≤ m) (hs : s ∈ Ioc 0 2) :
    jointFamily m s := by sorry

/-- Proposition 4.2. The coefficient is fixed before the little-o tolerance. -/
theorem exceptionalMultiplicity (n m : ℕ) (s M L ρ a b : ℝ) (A : Path n)
    (h : parameters n m s M L ρ) (hm : 2 ≤ m) (hs : saturated m s)
    (hA : admissible m s M L ρ a b A)
    (hnull : volume {x ∈ Icc a b | ∃ z : ℂ, (roots (A x)).count z = m} = 0) :
    ∀ δ > (0 : ℝ), nearZero fun ε => upper A ε a b δ (ε ^ (1/(m : ℝ))) := by sorry

/-- Theorem 4.3. The degree restriction depends on the frozen hypothesis. -/
theorem polynomialBackground (n : ℕ) (K M L : ℝ) (hn : 0 < n)
    (hK : 0 < K) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ C > (0 : ℝ), ∀ (a b ε h R : ℝ) (ζ : ℂ) (A Q : Path n) (P : Mesh) (p : ℕ → ℕ),
      a ≤ b → b-a ≤ L → positiveTime ε → ContinuousOn A (Icc a b) →
      (∀ x ∈ Icc a b, ‖A x‖ ≤ M) → pieces P p Q a b →
      (∀ x ∈ Icc a b, ‖Q x - A x‖ ≤ h) → h ≤ 1 → 1 ≤ R → ‖ζ‖ ≤ R →
      ∀ j, frozenDegrees A a b K j → intervalPairs a b fun x t =>
        Real.exp (-S A j x t/ε) * vol j (U (interp A Q ζ) ε x t) ≤
          C * Real.exp (C * pieceCost P p + C*R*h/ε) := by sorry

/-- Corollary 4.4, finite smoothness of arbitrary order, including β = 1. -/
theorem finiteSharp (n k : ℕ) (β : ℝ) (hn : 0 < n) (hβ : β ∈ Ioc 0 1) :
    frozenSharp n (cs k β) (smoothRate (k + β)) := by sorry

/-- Corollary 4.4, including the analytic case τ = 1. -/
theorem gevreySharp (n : ℕ) (τ L₀ : ℝ) (hn : 0 < n) (hτ : 1 ≤ τ) (hL : 0 < L₀) :
    frozenSharp n (fun M => gevrey τ M L₀) (gevreyRate τ) := by sorry


/-- Section 2.2, absolute enclosures and a conditional logarithmic bound.
Only the full image admits the unconditional relative estimate of Corollary 2.3. -/
theorem observationBound {n l : ℕ} (D : Matrix (Fin l) (Fin n) ℂ)
    (z zh : Vec n) (ε h : ℝ) (he : 0 < ε) (hz : ‖zh-z‖ ≤ h) :
    observation D z zh ε h := by sorry

/-- Proposition 5.1, contact and miss, including a fixed positive physical radius. -/
theorem levelBracket {n : ℕ} (A : Path n) (ε a a₀ b : ℝ) (v : Vec n)
    (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) (hv : entry A ε a a₀ b v) :
    let f := level A ε a v
    let xe := hit A ε a a₀ b v
    (xe = ⊤ ↔ ∀ x ∈ Icc a₀ b, f x < 0) ∧
    (∀ x : ℝ, xe = (x : EReal) ↔ firstReturn A ε a b v x) ∧
    (∀ δ > (0 : ℝ), ∀ x : ℝ, xe = (x : EReal) ↔
      x ∈ Ioc a b ∧ ‖act (U A ε x a) (δ • v)‖ = δ ∧
      ∀ y ∈ Ioo a x, ‖act (U A ε y a) (δ • v)‖ < δ) ∧
    ∀ (g : ℝ → ℝ) (h : ℝ), 0 ≤ h → approx a₀ b h f g → bracket a₀ b h g xe := by sorry

/-- Proposition 5.1 and (2.6), including samples and unit direction. -/
theorem levelFromExpansion (n m : ℕ) (s M L ρ K : ℝ)
    (h : parameters n m s M L ρ) (hK : 0 < K) :
    ∃ (C Cₖ c₀ : ℝ), 0 < C ∧ 0 < Cₖ ∧ 0 < c₀ ∧ nearZero fun ε =>
      ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        ∃ P : Mesh, P.onInterval a b ∧ P.budget m L C (scale m s ε) ε ∧
          diskBounds P A m ε a b C c₀ (scale m s ε) ∧
          degreesBound P A ε a b K Cₖ (scale m s ε) ∧ degreeHit P A ε a b K M Cₖ := by sorry

/-- Proposition 5.1, existence iff the final level is nonnegative, uniqueness
among all contacts, physical time, direction and the interior residual criterion. -/
theorem transverseHit {n : ℕ} (A : Path n) (ε a a₀ p b M κ K : ℝ)
    (v : Vec n) (k : ℝ → ℝ) (he : 0 < ε) (hA : IntegrableOn A (Icc a b))
    (hM : ∀ x ∈ Icc p b, ‖A x‖ ≤ M) (hk : clockData k a b K)
    (hout : outward A ε a a₀ p b κ v) :
    let f := level A ε a v
    ((∃ xe, firstReturn A ε a b v xe) ↔ 0 ≤ f b) ∧
    (0 ≤ f b → ∃! x, x ∈ Ioc a b ∧ f x = 0) ∧
    ∀ z ∈ Icc p b, ∀ h : ℝ, |f z| ≤ h →
      (interiorTest p b κ z h → ∃ xe, firstReturn A ε a b v xe) ∧
      ∀ xe, firstReturn A ε a b v xe → clockEstimate A ε a M κ K z xe h v k := by sorry

/-- Section 5.1 after (5.3), including nonintegral orders of contact. -/
theorem higherContact {n : ℕ} (A : Path n) (ε a a₀ b xe r ν μ h : ℝ)
    (v : Vec n) (g : ℝ → ℝ) (he : 0 < ε) (hA : IntegrableOn A (Icc a b))
    (hv : entry A ε a a₀ b v) (hx : firstReturn A ε a b v xe)
    (hc : contactOrder (level A ε a v) a₀ b xe r ν μ)
    (hg : approx a₀ b h (level A ε a v) g) (hh : 2*h < μ*r^ν) :
    let d := (2*h/μ)^(1/ν)
    finiteError (hitLevel a₀ b g (-h)) xe d ∧ finiteError (hitLevel a₀ b g h) xe d := by sorry


/-- Lemma 5.2. Existence of a frame, then the two-point construction for ANY
bounded spectral frame. In the second clause F is an arbitrary uniform bound. -/
theorem exactBlocks (n : ℕ) (M L g : ℝ) (hg : 0 < g) :
    (∃ F > (0 : ℝ), ∀ (G : Groups n) (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → ∃ P, spectralFrame G A P c b F) ∧
    ∀ F > (0 : ℝ), ∃ (C μ : ℝ), 0 < C ∧ 0 < μ ∧ nearZero fun ε =>
      ∀ (G : Groups n) (A P : Path n) (a c b : ℝ),
        separated G A a c b M L g → spectralFrame G A P c b F →
        ∃ K V : Path n,
          let T : Terminal n := ⟨G,A,a,c,b,ε,P,K,V⟩
          T.equations C ∧ T.factorization C μ ∧ T.rowIdentity := by sorry

/-- Construction 5.3, exact invariance under the discarded shear. -/
theorem projectRows {n : ℕ} (G : Groups n) (hG : G.valid) (Z : Mat n) (hZ : Z.det ≠ 0) :
    (residualRows G Z).det ≠ 0 ∧
    (∃! L : Mat n, G.lowerUnit L ∧ Z = L * residualRows G Z) ∧
    (∀ L : Mat n, G.lowerUnit L → residualRows G (L*Z) = residualRows G Z) ∧
    (∀ D : Mat n, G.diag D = D → D.det ≠ 0 →
      residualRows G (D*Z) = D * residualRows G Z) := by sorry

/-- Theorem 6.1, (6.1)–(6.6), with arbitrary upper measurements at c.
Only the equations and frame bounds are inputs. See Terminal.recovery. -/
theorem terminalRecovery (n : ℕ) (M L g F H₀ : ℝ) :
    ∃ (C μ cₛ : ℝ), 0 < C ∧ 0 < μ ∧ 0 < cₛ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        T.factorization C μ ∧ T.rowIdentity ∧
        ∀ W : ℕ → ℝ, T.majorizes W → T.recovery W C μ cₛ := by sorry

/-- Corollary 6.2, (6.12). The sharper estimate for lines and pairs
holds in any admissible group frame. -/
theorem integratedGaps (n : ℕ) (M L g F H₀ : ℝ) :
    (∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ → T.rough C) ∧
    ∀ M₂ δ : ℝ, ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        simplePairs T.G T.A T.c T.b M₂ δ → T.fine C := by sorry

/-- Corollary 6.2, (6.13)–(6.15), including cuts inside pairs. -/
theorem pairQuadrature (n : ℕ) (M L g M₂ δ : ℝ) :
    (∃ F > (0 : ℝ), ∀ (G : Groups n) (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → simplePairs G A c b M₂ δ →
        ∃ P, eigenFrame G A P c b F) ∧
    ∀ F H₀ : ℝ, ∃ (C cₛ : ℝ), 0 < C ∧ 0 < cₛ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
        ∀ W : ℕ → ℝ, T.majorizes W → T.quadrature W C cₛ := by sorry

/-- Section 6.2, fixed margin, weak margin and the two sufficient scales in (6.17). -/
theorem recoveryMargins (n : ℕ) (M L g F H₀ σ C₀ M₂ δ : ℝ) (hs : 0 < σ) :
    ∃ (C C₁ cₛ : ℝ), 0 < C ∧ 0 < C₁ ∧ 0 < cₛ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
      ∀ W, T.majorizes W → ∀ p ∈ Icc T.c T.b, ∀ h : Gauge,
        T.fixedMargin W h p σ C ∧ T.weakMargin W h p C₀ C cₛ ∧
        (2 ≤ T.G.largest → T.sufficient W h p (C₁*T.Δ) → T.Q h W p ≤ C*ε) ∧
        (simplePairs T.G T.A T.c T.b M₂ δ →
          T.sufficient W h p (ε * Real.log (1/ε) - C₀*ε) → T.Q h W p ≤ C*ε) := by sorry

/-- (6.16) with exact terminal rows. Either volume test is sufficient.
Existence from an interior predictor is part of predictedReturn. -/
theorem exactRowReturn (n : ℕ) (M L g F H₀ C₀ M₂ δ κ K : ℝ) (hk : 0 < κ) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
      ∀ W, T.majorizes W → ∀ p ∈ Icc T.c T.b,
        (T.Q .largest W p ≤ C₀*ε ∨ T.Q .selected W p ≤ C₀*ε) →
        (∀ x ∈ Icc p T.b, ∀ v : Vec n, v ≠ 0 →
          |ε * Real.log (‖act (T.Ux x) v‖ / ‖act (T.Y x) v‖)| ≤ C*ε^2) ∧
        T.predictedReturn T.Y p κ K C ∧
        (simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
          T.predictedReturn T.phaseY p κ K C) := by sorry

/-- End of §6.2. An actual Taylor terminal matrix exists, and all terminal
approximants at this accuracy recover the true first return. -/
theorem truncatedRowReturn (n m : ℕ) (s M L ρ M₁ g F H₀ C₀ M₂ δ κ K : ℝ)
    (h : parameters n m s M L ρ) (hk : 0 < κ) :
    ∃ (C C₁ : ℝ), 0 < C ∧ 0 < C₁ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M₁ L g F H₀ →
        admissible m s M L ρ T.a T.b T.A →
        let tol := Real.exp (-(2*M*L+1)/ε)
        (∃ P : Mesh, P.onInterval T.a T.b ∧ P.budget m L C (scale m s ε) ε ∧
          ‖truncOne P T.A ε (longDegree C₁ ε) T.b T.a - T.Ux T.b‖ ≤ tol) ∧
        ∀ Z : Mat n, ‖Z - T.Ux T.b‖ ≤ tol → ∀ W, T.majorizes W →
          T.inputApprox Z W C ∧
          ∀ p ∈ Icc T.c T.b, (T.Q .largest W p ≤ C₀*ε ∨ T.Q .selected W p ≤ C₀*ε) →
            T.predictedReturn (T.Yof Z) p κ K C ∧
            (simplePairs T.G T.A T.c T.b M₂ δ → eigenFrame T.G T.A T.P T.c T.b F →
              T.predictedReturn (T.phaseYof Z) p κ K C) := by sorry


/-- Proposition 7.1. The small threshold on τ expresses the uniform regime
τ = o(1) for the incoming estimate only. The converse is independent of this test. -/
theorem weightedConnection (n : ℕ) (B δ g c : ℝ)
    (hB : 0 < B) (hd : 0 < δ) (hg : 0 < g) (hc : 0 < c) :
    ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧
      ∀ (out inn : Side n) (Z : Mat n) (ε τ : ℝ),
        0 < ε → ε ≤ τ → out.valid ε τ B → inn.valid ε τ B → invBound Z B →
        connectionEstimates out inn Z ε τ C ∧
        (allRectangles out inn Z δ → degrees n fun j =>
          finiteError (minorMax out inn Z ε j) (out.leading j + inn.leading j) (C*ε)) ∧
        (onIncoming out inn Z δ →
          (τ ≤ η → incomingEstimate out inn Z ε τ g c C) ∧ attainable out inn Z ε C) := by sorry

/-- Theorem 7.2, (7.5)–(7.7). Two independent endpoints tend to infinity.
The derivative bounds act on an arbitrary input and use the undifferentiated
true output in each exterior degree. ξ coordinates can coincide. -/
theorem passageApproximation (n k : ℕ) (M g b x₀ σ : ℝ)
    (hb : 1 < b) (hx : 0 < x₀) (hs : 0 < σ) :
    ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧
    (∀ P : Passage n k, P.bounded M g → P.σ = σ → P.hasConnection C ∧
      ∀ ε, positiveTime ε → AnalyticOnNhd ℝ (P.A ε) univ ∧ cs 0 1 C (-1) b (P.A ε)) ∧
    ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      ∀ x ∈ Icc x₀ b, P.differentiableError l x C c := by sorry

/-- Theorem 7.2, strictly positive physical minors and generic full generation.
The dense set is relative to the indicated ball and is chosen after D. -/
theorem positiveCouplings (n k : ℕ) (J : RMat n) (M g : ℝ) (hJ : tridiagonal J) :
    ∃ (r σ₀ δ : ℝ), 0 < r ∧ 0 < σ₀ ∧ 0 < δ ∧
    ∀ (G : Groups n) (D : RMat n) (γ : ℕ → ℝ), driftClass G D γ M g →
      (∀ B ∈ Metric.ball J r, ∀ σ ∈ Ioo 0 σ₀, ∀ ξ : Fin k → ℝ, (∀ i, |ξ i| ≤ M) →
        let P : Passage n k := ⟨G,D,γ,B,ξ,σ⟩
        positiveMinors P.connector δ) ∧
      ∃ O : Set (RMat n), IsOpen O ∧ O ⊆ Metric.ball J r ∧ Metric.ball J r ⊆ closure O ∧
        ∀ B ∈ O, ∀ σ ∈ Ioo 0 σ₀, ∀ ξ : Fin k → ℝ, ∀ ε, positiveTime ε →
          generates ((⟨G,D,γ,B,ξ,σ⟩ : Passage n k).A ε) := by sorry

/-- Corollary 7.3. Uniform on bounded parameter sets with fixed margins and σ.
The actual connector from (7.6) is used in all losses. -/
theorem attainedVolumes (n k : ℕ) (M g b σ δ c x₀ : ℝ)
    (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ) (hc : 0 < c) (hx : 0 < x₀) :
    ∃ C > (0 : ℝ), ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
      positiveMinors P.connector δ →
      (∀ x ∈ Icc x₀ b, P.attained l x C) ∧ P.firstEnvelope l b c C ∧ P.realizes l C := by sorry

/-- Corollary 7.3, range of limiting exits at fixed data and the superexponential
accuracy of the model's unit level in position, physical time and direction. -/
theorem passageReturns (n k : ℕ) (M g b σ δ c : ℝ)
    (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ) (hc : 0 < c) :
    (∀ P : Passage n k, P.bounded M g → P.σ = σ → positiveMinors P.connector δ →
      P.variableLimits b) ∧
    ∃ r > (0 : ℝ), ∀ x₀ ∈ Ioo 0 r, ∃ (C μ : ℝ), 0 < C ∧ 0 < μ ∧
      ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
        positiveMinors P.connector δ → P.superReturn l b x₀ c C μ := by sorry

/-- Theorem 7.4. The alternating minor input is fixed, not chosen along the sequence.
The open delay component, its two endpoints and the bounded-α correction are all retained. -/
theorem fixedCancellation {n k : ℕ} (P : Passage n k) (M g b δ ω : ℝ)
    (hb : 1 < b) (hP : P.bounded M g) (hd : 0 < δ)
    (hm : positiveMinors P.connector δ) (hr : P.rotating ω) :
    P.fixedInput ω ∧
    (∀ x₀ > (0 : ℝ), ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ P.suppression ω b x₀ C c) ∧
    P.limitSet b (fun v => v = P.w) = P.exitInterval ∧
    (∀ x ∈ Ioo (P.endpoint 0) (P.endpoint P.starIndex), P.window ω b x) ∧
    P.mixture ω b := by sorry

/-- (7.12)–(7.13), including simultaneous contributions to physical time. -/
theorem manyGroups {n k : ℕ} (P : Passage n k) (M g b δ ω : ℝ)
    (hb : 1 < b) (hP : P.bounded M g) (hd : 0 < δ)
    (hm : positiveMinors P.connector δ) (hr : P.rotating ω) :
    (∀ x₀ > (0 : ℝ), ∃ (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ᶠ l in atTop,
      ∀ x ∈ Icc x₀ b, ∀ v : Vec n, ‖v‖ = 1 → supported P.E v →
        |‖act (P.exact l x) v‖^2 - P.rotationSum ω l x v| ≤ C*Real.exp (-c*l^2)) ∧
    P.many ω b := by sorry


open Examples

/-- Example 6.3, realization and exact prediction, uniform on compact
parameter boxes. The flow is on the entire passage from −1. -/
theorem shearRealization (l u₁ : ℝ) (hl : 0 < l) (hu : l ≤ u₁) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ u ∈ Icc l u₁, ∀ r ∈ Icc l u₁,
        (∃ A, shearPath A u r ε ∧ cs 0 1 C (-1) 1 A) ∧
        ∀ A, shearPath A u r ε → ∀ x ∈ Icc (0 : ℝ) 1,
          let T := experiment A ε
          T.Y x = shear u r ε x false ∧ T.gaps 0 x = x ∧ T.χ 0 x = Real.exp (-x/ε) := by sorry

/-- Example 6.3, an early hit and the relative error at equality. -/
theorem shearEarly (p u r : ℝ) (hp : 0 < p) (hu : p < u) (hr : u < r) (h : r < 1) :
    ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), nearZero fun ε =>
      (∀ A, shearPath A u r ε →
        let T := experiment A ε
        let v := coord 2 0
        |T.loss .largest (actualCap T) 0 - r| ≤ C*ε ∧
        (∀ x ∈ Icc (0 : ℝ) 1, ‖act (T.Y x) v‖ = 1 ↔ x = (u+r)/2) ∧
        ∃ xe, firstReturn A ε (-1) 1 v xe ∧ |xe-u| ≤ η) ∧
      ∀ A, shearPath A p p ε →
        let T := experiment A ε
        let v := coord 2 0
        ‖act (T.Ux p) v - act (T.Y p) v‖ / ‖act (T.Ux p) v‖ = 1 / Real.sqrt 2 := by sorry

/-- Example 6.3, sharp coefficient of the logarithmic error for both signs. -/
theorem shearTwoSigns (p u r : ℝ) (hp : 0 < p) (hu : p < u) (hu₁ : u < 1)
    (hr : 1 < r) (hr₁ : r < 2-u) :
    ∃ C > (0 : ℝ), ∀ η > (0 : ℝ), nearZero fun ε =>
      ∀ A, shearPath A u r ε →
        let T := experiment A ε
        shearSigns A p r ε C ∧ |T.Q .largest (actualCap T) 1 - 1| ≤ η ∧
        |ε/2 * Real.log (1+Real.exp (2*(r-p)/ε)) - (r-p)| ≤ η := by sorry

/-- Example 6.3, threshold family, with the exact equation for the time shift. -/
theorem shearEndpoint (p μ : ℝ) (hp : p ∈ Ioo 0 1) (hm : 0 < μ) :
    ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ nearZero fun ε =>
      let h := ε^μ
      let r := p+ε*Real.log h
      let u := p+ε/2*Real.log (2/(1+h^2))
      (∃ A, shearPath A u r ε) ∧ ∀ A, shearPath A u r ε → shearThreshold A p ε μ c C := by sorry

/-- Example 6.4, the larger block. Includes (6.19), the strictly positive
margin, actual and predicted levels and both sharp errors. -/
theorem pulseReturn (r : ℕ) (p : ℝ) (hr : 2 ≤ r) (hp : p ∈ Ioo 0 1) :
    (∃ u, pulse r u) ∧ ∀ u, pulse r u →
      pulseAverage r u < pulseRate r u ∧
      ∃ B > (0 : ℝ), ∀ C₁ ≥ B, ∃ (c C : ℝ), 0 < c ∧ 0 < C ∧ nearZero fun ε =>
        let d := pulseScale r ε
        let F := slowBlock r u ε
        (∀ x ∈ Icc (0 : ℝ) 1,
          |level F ε 0 (coord r 0) x - pulseRate r u*d*x| ≤ C*ε ∧
          |S F 1 x 0 - pulseAverage r u*d*x| ≤ C*ε) ∧
        ∃ A, pulseEffect r u p C₁ ε c C A := by sorry


/-- Fixed D in Corollary 7.3, with varying coupling and collision parameters.
The inputs can realize finite and infinite limiting losses. -/
theorem fixedDriftLimits {n k : ℕ} (P : ℝ → Passage n k) (G : Groups n) (D : RMat n)
    (γ : ℕ → ℝ) (M g σ δ b : ℝ) (hd : 0 < δ) (hb : 1 < b)
    (h : varyingData P G D γ M g σ δ) :
    (∃ C > (0 : ℝ), varyingLosses P G C) ∧ varyingReturns P G γ b := by sorry

/-- Introduction §1.1 and §6.2. Attainment just at proper cumulative cuts gives
recovery everywhere a fixed distance from c. No rate of convergence is required. -/
theorem recoveryFromAttainment (n m : ℕ) (s M L ρ M₁ g F H₀ r : ℝ)
    (h : parameters n m s M L ρ) (hr : 0 < r) :
    ∃ C₀ C μ : ℝ, 0 < C₀ ∧ 0 < C ∧ 0 < μ ∧
    ∀ T : ℝ → Terminal n, admissibleTerminalFamily T m s M L ρ M₁ g F H₀ →
      attainedCuts T → ∀ η > (0 : ℝ), nearZero fun ε =>
        let t := T ε
        let W := t.spectralCap m s C₀
        t.majorizes W ∧ (t.G.cuts fun i => |t.loss .largest W i| ≤ η) ∧
        ∀ x ∈ Icc (t.c+r) t.b, t.Q .largest W x ≤ Real.exp (-μ/ε) ∧
          twoSided (t.Ux x * (t.Y x)⁻¹) (C*ε) ∧
          twoSided (t.Ux x * (t.correctedY x)⁻¹) (C*Real.exp (-μ/ε)) := by sorry

/-- End of §3.4, an arbitrary common modulus and an optional prefactor test. -/
theorem modulusGrowth (n m : ℕ) (M L ρ : ℝ) (hm : m ∈ Icc 2 n) (hr : 0 < ρ) :
    ∃ C c c₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < c₀ ∧
    ∀ ω d : ℝ → ℝ, MonotoneOn ω (Ici 0) → ω 0 = 0 →
      Tendsto ω (𝓝[>] 0) (𝓝 0) → Tendsto d (𝓝[>] 0) (𝓝 0) →
      (nearZero fun ε => ε ≤ d ε ∧ ω (ε/d ε) ≤ c*(d ε)^m) →
      nearZero fun ε => ∀ (a b : ℝ) (A : Path n), modulusClass m M L ρ a b ω A →
        (∃ P : Mesh, P.onInterval a b ∧ P.budget m L C (d ε) ε ∧
          diskBounds P A m ε a b C c₀ (d ε)) ∧
        (ε*Real.log (1/ε) ≤ d ε → upper A ε a b C (d ε)) := by sorry

end Crossing
