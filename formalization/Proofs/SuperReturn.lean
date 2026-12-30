module

public import Proofs.ExitData

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

namespace Passage
variable {H : ℝ}

theorem ExitData.super (h : P.ExitData l b x₀ c M K H C μ) (hb : 1 < b)
    (hx : 0 < x₀) (hK : 0 < K) (hC : 0 < C) (hp : P.bounded M g) :
    P.superReturn l b x₀ c ((K⁻¹+2*(b*|M|+1)*K⁻¹+1)*(2*C)) μ := by
  intro v hv hE
  have hh := h.levels v hv hE
  have hl := zero_lt_one.trans_le h.one
  have hε : 0 < 1/l := by positivity
  have hv' := norm_ne_zero_iff.mp (show ‖v‖ ≠ 0 by rw [hv];norm_num)
  have hA := (P.cont_A (1/l)).integrableOn_Icc (a := -1) (b := b) (μ := volume)
  let L := b*|M|+1
  let d := 2*(C*exp (-μ*l^2))
  have hd : 0 < d := by unfold d;positivity
  have hb' : 0 < b := by linarith
  have hL : 0 < L := by unfold L;positivity
  have hbase : 0 ≤ 2*L*K⁻¹*d := by positivity
  have hneg : (-1:ℝ) ≤ x₀ := by linarith
  refine ⟨hh.model,?_⟩
  intro z hz hz₁
  have hz₀ := (model_level_zero h.det hl hv').mpr hz₁
  have hlev := (h.approx _ hz).level hp.groups.dim_pos hv' h.err hl
  rw [hz₀,zero_sub,abs_neg] at hlev
  obtain ⟨xe,hxe⟩ := hh.hit
  have hloc := hh.compare hK hz hlev hxe
  have ht : |xe-z| ≤ (1/l)*d/K := hloc
  have hdirec := direction_bound hneg (hz.1.trans hz.2) hA (left_mem_Icc.mpr (by linarith))
    hv' hε (fun t ht => h.cap t (Icc_subset_Icc_left hneg ht)) hz (hh.inside _ hxe).1
  have hvdir := ((h.approx _ hz).vector hp.groups.dim_pos hv' h.err).1
  rw [show unit (act (P.model l z) v) = act (P.model l z) v by rw [unit,hz₁,inv_one,one_smul],
    norm_sub_rev] at hvdir
  have hc : K⁻¹*d ≤ (K⁻¹+2*L*K⁻¹+1)*d := by
    rw [add_mul,add_mul,one_mul];linarith
  have hphys : l * |xe-z| ≤ K⁻¹*d := by
    apply (mul_le_mul_of_nonneg_left ht hl.le).trans_eq
    field_simp
  have hdir : ‖direction (P.A (1/l)) (1/l) (-1) v xe -
      direction (P.A (1/l)) (1/l) (-1) v z‖ ≤ 2*L*K⁻¹*d := by
    apply hdirec.trans
    apply (mul_le_mul_of_nonneg_left ht (by change 0 ≤ 2*L/(1/l);positivity)).trans_eq
    change 2*L/(1/l)*_ = _
    field_simp
  rw [mul_assoc _ (2*C),mul_assoc 2 C]
  refine ⟨xe,hxe,?_,?_,?_⟩
  · exact (le_mul_of_one_le_left (abs_nonneg _) h.one).trans (hphys.trans hc)
  · rw [← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_of_pos hl]
    exact hphys.trans hc
  refine (norm_sub_le_norm_sub_add_norm_sub _ (direction (P.A (1/l)) (1/l) (-1) v z) _).trans
    ((add_le_add hdir hvdir).trans ?_)
  change 2*L*K⁻¹*d + d ≤ (K⁻¹+2*L*K⁻¹+1)*d
  rw [add_mul,one_mul,add_mul]
  linarith [show 0 ≤ K⁻¹*d by positivity]

theorem super_uniform (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ)
    (hc : 0 < c) :
    ∃ r > (0 : ℝ), ∀ x₀ ∈ Ioo 0 r, ∃ (C μ : ℝ), 0 < C ∧ 0 < μ ∧
      ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g → P.σ = σ →
        positiveMinors P.connector δ → P.superReturn l b x₀ c C μ := by
  by_cases hg : 0 < g
  · obtain ⟨r,hr,h⟩ := exit_data n k hb hs hd hc hg M
    refine ⟨r,hr.1,?_⟩
    intro x₀ hx
    obtain ⟨K,H,C,μ,hK,_,hC,hμ,hh⟩ := h x₀ hx
    have hb' : 0 < b := by linarith
    refine ⟨(K⁻¹+2*(b*|M|+1)*K⁻¹+1)*(2*C),μ,by positivity,hμ,?_⟩
    filter_upwards [hh] with l hl P hp hσ hm
    exact (hl P hp hσ hm).super hb hx.1 hK hC hp
  exact ⟨1,one_pos,fun _ _ => ⟨1,1,one_pos,one_pos,
    Eventually.of_forall fun _ _ hp => False.elim (hg hp.gap_pos)⟩⟩

end Passage
end Crossing
