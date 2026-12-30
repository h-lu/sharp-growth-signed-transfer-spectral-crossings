module

public import Proofs.EigenBasis

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

open Spectral

theorem eigenFrame.mono (h : eigenFrame G A P c b F) (hF : F ≤ K) :
    eigenFrame G A P c b K :=
  ⟨h.1.mono hF,h.2.1,fun y hy => ⟨((h.2.2 y hy).1.trans hF),(h.2.2 y hy).2⟩⟩

theorem simplePairs.in_region (h : simplePairs G A c b M₂ δ) (ha : separated G A a c b M L g)
    (hx : x ∈ Icc c b) : A x ∈ pairRegion G M g δ := by
  obtain ⟨hr,_,hs,hg⟩ := h.2.2 x hx
  exact ⟨(ha.in_region hx).1,hr,hs,hg⟩

theorem pair_frame (hG : G.valid) (M L M₂ : ℝ) (hg : 0 < g) (hd : 0 < δ) :
    ∃ F > (0 : ℝ), ∀ (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → simplePairs G A c b M₂ δ → ∃ P, eigenFrame G A P c b F := by
  have hs := compact_pairs hG hd M g
  have hq := fun Y (hy : Y ∈ pairRegion G M g δ) => sector_splitting hG hg hy
  obtain ⟨F,hF,hf⟩ := frames hs hq (column_orthogonal n) (fun _ hy => seed_pairs hG hg hy)
    (fun _ hy _ hp => rebase_partners hG hg hy hp) M M₂ L
  refine ⟨F,hF,?_⟩
  intro A a c b ha h
  have hy : ∀ y ∈ Icc c b, A y ∈ pairRegion G M g δ := fun _ hx => h.in_region ha hx
  obtain ⟨X,hX,hb,hc,h₂⟩ := hf A c b ha.cb ha.length' ha.smooth
    (fun _ hx => ⟨hy _ hx,(ha.in_region hx).2⟩)
  have ht := h₂ ⟨h.2.1,fun x hx => (h.2.2 x hx).2.1⟩
  let B := driver Finset.univ (poleProject G) A c b
  have hp := spectralFrame.of_aligned ha hb (fun y hx => sector_aligned hG hg (hy _ hx) (hc y hx))
  refine ⟨_,hp,ht.1,?_⟩
  intro y hx
  refine ⟨ht.2 _ hx,sector_diagonal hG hg (hy _ hx) (hc y hx) (hp.det hx),?_⟩
  have hr : realMat (U B 1 y c) :=
    transport_real (swap hG) ha.cb ha.smooth (fun _ hx => hq _ (hy _ hx))
      (fun _ _ hx => pole_bar hG hg (hy _ hx) _) hx
  intro i j hij he k
  exact congrArg (fun v : Vec n => v k) (hX.mul hr i j hij he)

theorem pairFrames (n : ℕ) (M L g M₂ δ : ℝ) :
    ∃ F > (0 : ℝ), ∀ (G : Groups n) (A : Path n) (a c b : ℝ),
      separated G A a c b M L g → simplePairs G A c b M₂ δ →
        ∃ P, eigenFrame G A P c b F := by
  by_cases hg : 0 < g
  · by_cases hd : 0 < δ
    · let p := fun (G : Groups n) F => ∀ (A : Path n) (a c b : ℝ),
        separated G A a c b M L g → simplePairs G A c b M₂ δ → ∃ P, eigenFrame G A P c b F
      have hm : ∀ G F K, F ≤ K → p G F → p G K := by
        intro G F K h hp A a c b ha h'
        obtain ⟨P,hP⟩ := hp A a c b ha h'
        exact ⟨P,hP.mono h⟩
      obtain ⟨F,hF,h⟩ := uniform_groups (p := p) (fun _ hG => pair_frame hG M L M₂ hg hd) hm
      exact ⟨F,hF,fun G A a c b ha => h G ha.groups A a c b ha⟩
    exact ⟨1,one_pos,fun _ _ _ _ _ _ h => (hd h.1).elim⟩
  exact ⟨1,one_pos,fun _ _ _ _ _ h => (hg h.posG).elim⟩

end Crossing

