module

public import Proofs.Decay

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Truncate
open Real Propagation
variable {n m j N : ℕ} {s M L ρ K C D q r R ε d a b x t : ℝ}
  {A : Path n} {P : Mesh}

def count (n m : ℕ) (s M L C K : ℝ) :=
  max 1 (max ((finalCost n m C + K) / log 2)
    ((finalCost n m C + C + (K+reserve n M L))/theta m s))

theorem count_spec :
    1 ≤ count n m s M L C K ∧
      (finalCost n m C + K) / log 2 ≤ count n m s M L C K ∧
      (finalCost n m C + C + (K+reserve n M L))/theta m s ≤ count n m s M L C K := by
  suffices h : count n m s M L C K ≤ count n m s M L C K by
    conv_lhs at h => unfold count
    simpa only [max_le_iff] using h
  exact le_rfl

theorem both (hp : parameters n m s M L ρ) (hC : 0 < C) (K : ℝ) :
    nearZero fun ε => ∀ (a b : ℝ) (A : Path n) (P : Mesh), admissible m s M L ρ a b A →
      diskBounds P A m ε a b C 1 (scale m s ε) →
      degreesBound P A ε a b K (count n m s M L C K) (scale m s ε) := by
  have hs := hp.2.2.1
  have hθ := theta_pos hp.1 hs
  have hr := reserve_nonneg n hp.bounds.1 hp.bounds.2.1
  unfold nearZero
  filter_upwards [scale_small hp.1 hs, log_small hp.1 hs,
    eps_tends.eventually_lt_const zero_lt_one] with ε hh hlog he'
  obtain ⟨he,hde,hR⟩ := hh
  have hd : scale m s ε ≤ 1 := by linarith [(le_div_iff₀ (he.trans_le hde)).mp hR]
  obtain ⟨-,h1,h2⟩ := count_spec (n := n) (m := m) (s := s) (M := M) (L := L)
    (C := C) (K := K)
  intro a b A P ha hb j hj t ht x hx
  have h3 := (hb j hj t ht x hx 2 ⟨le_rfl,hR⟩).2
  have h4 := (hb j hj t ht x hx (1/scale m s ε) ⟨hR,le_rfl⟩).2
  have h5 := (h4 _).trans (long_decay hC he he' hde hd hR hlog hj.2 hθ h2)
  refine ⟨(h3 _).trans (short_decay hC he hde hd hlog hj.2 h1),h5.trans ?_,
    relative hp.bounds.1 ha he ht hx hj.2 h5⟩
  rw [exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith) he.le

end Truncate

namespace Propagation
variable {n m : ℕ} {s M L ρ : ℝ}

theorem Grids.upper (g : Grids n m s M L ρ) (h : parameters n m s M L ρ) :
    ∃ C > (0 : ℝ), nearZero fun ε =>
      ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        fundamental A ε a b ∧ Crossing.upper A ε a b C (scale m s ε) ∧
        perturbed A m ε a b C (scale m s ε) ∧ topDegree A ε a b := by
  obtain ⟨C,hC,hg⟩ := g
  have hc := zero_lt_one.trans_le hC
  refine ⟨finalCost n m C,hc.trans_le (finalCost_ge n m hc.le),?_⟩
  unfold nearZero
  filter_upwards [hg,scale_small h.1 h.2.2.1,log_small h.1 h.2.2.1] with ε hε hh hl
  obtain ⟨he,hd,hr⟩ := hh
  intro a b A ha
  obtain ⟨P,hp,-,hf⟩ := hε a b A ha
  obtain ⟨hu,hp'⟩ := hf.upper_perturbed hp ha.2.2.1.continuous hc he hd hr hl
  exact ⟨fundamentalMatrix n a b ε A ha.1 he ha.int,hu,hp',exact_top ha.1 ha.int he⟩

theorem Grids.disk (g : Grids n m s M L ρ) (h : parameters n m s M L ρ) :
    ∃ (C c₀ : ℝ) (P : ℝ → ℝ → ℝ → Path n → Mesh), 0 < C ∧ 0 < c₀ ∧
      (nearZero fun ε => ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
        let d := scale m s ε
        let mesh := P ε a b A
        mesh.onInterval a b ∧ mesh.budget m L C d ε ∧ 2 ≤ c₀/d ∧
        diskBounds mesh A m ε a b C c₀ d) ∧
      ∀ K > (0 : ℝ), ∃ Cₖ > (0 : ℝ), nearZero fun ε =>
        ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
          degreesBound (P ε a b A) A ε a b K Cₖ (scale m s ε) := by
  classical
  obtain ⟨C,hC,hg⟩ := g
  have hc := zero_lt_one.trans_le hC
  let test := fun (ε a b : ℝ) (A : Path n) (P : Mesh) =>
    P.onInterval a b ∧ P.budget m L C (scale m s ε) ε ∧
      estimate P A m a b ε (scale m s ε) C
  let P := fun ε a b A => if hh : ∃ P, test ε a b A P then hh.choose else Mesh.grid a b 1
  have hp : nearZero fun ε => ∀ (a b : ℝ) (A : Path n), admissible m s M L ρ a b A →
      let d := scale m s ε
      let mesh := P ε a b A
      mesh.onInterval a b ∧ mesh.budget m L C d ε ∧ 2 ≤ 1/d ∧
        diskBounds mesh A m ε a b C 1 d := by
    unfold nearZero
    filter_upwards [hg,scale_small h.1 h.2.2.1] with ε hε hh
    intro a b A ha
    have ht : ∃ P, test ε a b A P := hε a b A ha
    have ht' : test ε a b A (P ε a b A) := by
      unfold P
      rw [dite_eq_left ht]
      exact ht.choose_spec
    exact ⟨ht'.1,ht'.2.1,hh.2.2,ht'.2.2.disk ht'.1 ha.2.2.1.continuous hh.1⟩
  refine ⟨C,1,P,hc,zero_lt_one,hp,?_⟩
  intro K _
  refine ⟨Truncate.count n m s M L C K,zero_lt_one.trans_le Truncate.count_spec.1,?_⟩
  unfold nearZero
  filter_upwards [hp,Truncate.both h hc K] with ε hp' ht
  intro a b A ha
  exact ht a b A _ ha (hp' a b A ha).2.2.2

end Propagation
end Crossing
