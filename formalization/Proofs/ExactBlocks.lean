module

public import Proofs.FrameFamily
public import Proofs.ExactFlow

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Spectral

theorem separated.in_region (ha : separated G A a c b M L g) (hx : x ∈ Icc c b) :
    A x ∈ Spectral.region G M g ∧ ‖diffAt A c b x‖ ≤ M := by
  have h := ha.bound hx
  refine ⟨⟨?_,fun _ hi => ha.gap_le hx hi⟩,(le_add_of_nonneg_left (norm_nonneg _)).trans h⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans h

theorem spectralFrame.mono (h : spectralFrame G A P c b F) (hF : F ≤ K) :
    spectralFrame G A P c b K := by
  refine ⟨h.1,?_⟩
  intro y hy
  obtain ⟨hd,h₁,h₂,h₃,hr⟩ := h.2 y hy
  exact ⟨hd,h₁.trans hF,h₂.trans hF,h₃.trans hF,hr⟩

theorem spectralFrame.of_aligned (ha : separated G A a c b M L g)
    (hb : bounded P c b F) (hp : ∀ x ∈ Icc c b, aligned G (A x) (P x)) :
    spectralFrame G A P c b F := by
  refine ⟨hb.1,?_⟩
  intro y hy
  obtain ⟨hd,h₁,h₂,h₃⟩ := hb.2 y hy
  exact ⟨hd,h₁,h₂,h₃,(hp _ hy).diag ha.groups hd,fun _ hi =>
    (hp _ hy).ordered ha.groups hd ha.posG (ha.in_region hy).1.2 hi⟩

theorem group_frame (hG : G.valid) (M L : ℝ) (hg : 0 < g) :
    ∃ F > (0 : ℝ), ∀ (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → ∃ P, spectralFrame G A P c b F := by
  have hq := fun Y (hy : Y ∈ Spectral.region G M g) => group_splitting hG hg hy.2
  have hinit : ∀ Y ∈ Spectral.region G M g, ∃ X, compatible (Finset.range G.count)
      (grouped G) (mask G) Y X ∧ X.det ≠ 0 ∧ True := by
    intro Y hy
    obtain ⟨u,hu,ho⟩ := ordered_labels Y
    exact ⟨_, compatible_iff.mpr (initial_aligned hG hg hy.2 hu ho), initial_det hu,trivial⟩
  obtain ⟨F,hF,hf⟩ := frames (H := fun _ => True) (compact_region hG M g)
    hq (group_orthogonal G) hinit (fun _ _ _ _ => trivial) M 0 L
  refine ⟨F,hF,?_⟩
  intro A a c b ha
  obtain ⟨X,_,h₁,h₂,_⟩ := hf A c b ha.cb ha.length' ha.smooth fun _ hx => ha.in_region hx
  exact ⟨_,spectralFrame.of_aligned ha h₁ (fun _ hx => compatible_iff.mp (h₂ _ hx))⟩

theorem exactBlocks (n : ℕ) (M L g : ℝ) (hg : 0 < g) :
    (∃ F > (0 : ℝ), ∀ (G : Groups n) (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → ∃ P, spectralFrame G A P c b F) ∧
    ∀ F > (0 : ℝ), ∃ (C μ : ℝ), 0 < C ∧ 0 < μ ∧ nearZero fun ε =>
      ∀ (G : Groups n) (A P : Path n) (a c b : ℝ),
        separated G A a c b M L g → spectralFrame G A P c b F →
        ∃ K V : Path n,
          let T : Terminal n := ⟨G,A,a,c,b,ε,P,K,V⟩
          T.equations C ∧ T.factorization C μ ∧ T.rowIdentity := by
  refine ⟨?_,exactBlockFlow n M L g hg⟩
  let p := fun (G : Groups n) F => ∀ (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → ∃ P, spectralFrame G A P c b F
  have hm : ∀ G F K, F ≤ K → p G F → p G K := by
    intro G F K h hp A a c b ha
    obtain ⟨P,hP⟩ := hp A a c b ha
    exact ⟨P,hP.mono h⟩
  obtain ⟨F,hF,h⟩ := uniform_groups (p := p) (fun _ hG => group_frame hG M L hg) hm
  exact ⟨F,hF,fun G A a c b ha => h G ha.groups A a c b ha⟩

end Crossing

