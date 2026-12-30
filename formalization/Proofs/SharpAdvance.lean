module

import Proofs.Unused
public import Proofs.FirstAdvance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Sharp
open Examples Perron Real
variable {m j : ℕ} {s K γ α ε a b x y C M d : ℝ} {u : ℝ → ℝ} {F : Path m}

theorem eps_small (hm : 2 ≤ m) (hs : 0 < s) (C : ℝ) (hM : 0 < M) :
    nearZero fun ε => C*ε < M*scale m s ε := by
  have hh := (eps_div_scale hm hs).const_mul C
  rw [mul_zero] at hh
  unfold nearZero
  filter_upwards [near_pos,hh.eventually_lt_const hM] with ε he h
  exact (div_lt_iff₀ (scale_pos m s he)).mp (by rw [mul_div_assoc];exact h)

theorem derive {G : ℝ → Path m} (hm : 2 ≤ m) (hs : s ∈ Ioc (0:ℝ) 2)
    (hα : 0 ≤ α) (hg : 0 < margin m γ α) (h : base m s γ α G) :
    ∃ K > (0:ℝ), sharpWitness m s K γ α (fun ε => drift (G ε) K) := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨M,C,hM,hC,hG⟩ := h
  let K := 2*M+1
  have hK : 0 < K := by unfold K;positivity
  have hm1 : 1 < (m:ℝ) := by exact_mod_cast hm
  have hgap := gap_pos hm hα hg
  have hab : (-1:ℝ) < 3/2 := by norm_num
  obtain ⟨D,hD,hdr⟩ := Smooth.fixed_regular
    (F := fun t => (K*t) • (1 : Mat m)) (by fun_prop) hab hs
  refine ⟨K,hK,D+M,margin m γ α / ((m:ℝ)-1),errorCost K C,by positivity,
    div_pos hg (by linarith),by unfold errorCost;positivity,hα,hgap,?_⟩
  have hl := eps_tends.const_mul C
  rw [mul_zero] at hl
  have hv := norm_ne_zero_iff.mp ((norm_coord (show 0 < m by omega)).trans_ne one_ne_zero)
  unfold nearZero
  filter_upwards [near_pos,hG,hl.eventually_lt_const (show 0 < K/2 by positivity),
    eps_small hm hs.1 (2*C) (sub_pos.mpr hgap),
    eps_small hm hs.1 ((1+((m:ℝ)-1)^2)*C) hg] with ε he hG' hε hsmall hε'
  obtain ⟨hc,hr,hrl,ht,hi,hb⟩ := hG'
  have hd := scale_pos m s he
  have ha (t) (hx : t ∈ Icc (-1:ℝ) (3/2)) :
      |level (drift (G ε) K) ε (-1) (coord m 0) t -
        (K*(t^2-1)/2 + γ*scale m s ε*(t+1))| ≤ C*ε ∧
      |S (drift (G ε) K) 1 t (-1) -
        (K*(t^2-1)/2 + α*scale m s ε*(t+1))| ≤ C*ε := by
    rw [drift_level hc K _ _ _ he hv hx.1,drift_S hc,neg_sq,one_pow,
      add_sub_add_left_eq_sub,add_sub_add_left_eq_sub]
    exact hb t hx
  refine ⟨⟨hab.le,by norm_num,hdr.add hr hab,?_⟩,fun t _ => drift_real K (hrl t),
    drift_irred hi K,?_,advance_pair hm hc hr hK (by unfold K;linarith)
      hα hgap he hd hC hε.le hsmall ha⟩
  · intro t _
    exact fun z => (Multiset.card_le_card (Multiset.filter_le _ _)).trans (roots_card _).le
  · have ht' := ha 1 (by norm_num)
    simp only [one_pow,sub_self,mul_zero,zero_div,zero_add,one_add_one_eq_two,
      mul_comm _ (2:ℝ),← mul_assoc] at ht'
    exact sharp_all hm (drift_cont hc K) he hd (top_zero hc ht he _) hα hC hε'.le ht'.1 ht'.2

end Sharp

open Examples

namespace Support
theorem lowerWitnesses (m : ℕ) (s : ℝ) (hm : 2 ≤ m) (hs : s ∈ Ioc 0 2) :
    (saturated m s → ∃ K > (0 : ℝ),
      sharpWitness m s K 1 0 (unusedAt 197228268 77 => polynomialPath m K)) ∧
    (¬ saturated m s → ∃ (K : ℝ) (u : ℝ → ℝ), 0 < K ∧ pulse m u ∧
      sharpWitness m s K (pulseRate m u) (pulseAverage m u) (pulsePath m s K u)) := by
  constructor
  · intro hu
    obtain ⟨K,hK,h⟩ := Sharp.derive hm hs (le_refl (0:ℝ))
      (by simp [Sharp.margin]) (Sharp.twist_base hm hs hu)
    exact ⟨K,hK,by rw [Sharp.twist_eq hm];exact h⟩
  · intro hu
    obtain ⟨u,hp⟩ := Pulses.exists_pulse m hm
    obtain ⟨ha,hg⟩ := Sharp.pulse_gap hm hp
    obtain ⟨K,hK,h⟩ := Sharp.derive hm hs ha (sub_pos.mpr hg) (Sharp.pulse_base hm hs hp hu)
    refine ⟨K,u,hK,hp,?_⟩
    rw [show pulsePath m s K u = _ from funext (Sharp.pulse_eq m s K u)]
    exact h

end Support

theorem sharpAdvance (m : ℕ) (s : ℝ) (hm : 2 ≤ m) (hs : s ∈ Ioc 0 2) :
    jointFamily m s := by
  have pack (K γ α : ℝ) (F : ℝ → Path m) (hK : 0 < K) (h : sharpWitness m s K γ α F)
      (hfix : saturated m s → fixedPolynomial F (-1) (3/2)) : jointFamily m s := by
    obtain ⟨M,c,C,hM,hc,hC,hα,hγ,hF⟩ := h
    exact ⟨F,M,1,c,C,K,γ,α,hM,zero_lt_one,hc,hC,hK,hα,hγ,hfix,hF⟩
  obtain ⟨hl,hr⟩ := Support.lowerWitnesses m s hm hs
  by_cases hu : saturated m s
  · obtain ⟨K,hK,h⟩ := hl hu
    exact pack _ _ _ _ hK h (fun _ => Sharp.fixed hm K)
  · obtain ⟨K,u,hK,_,h⟩ := hr hu
    exact pack _ _ _ _ hK h (fun h' => (hu h').elim)

end Crossing
