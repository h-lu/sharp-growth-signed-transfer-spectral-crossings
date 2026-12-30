module

public import Proofs.ModelEstimates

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

theorem uniform_model (n k : ℕ) (M g : ℝ) (hb : 1 < b) (hs : 0 < σ) (hd : 0 < δ)
    (hc : 0 < c) : ∃ H > (0:ℝ), ∀ᶠ l in atTop, ∀ P : Passage n k, P.bounded M g →
      P.σ = σ → positiveMinors P.connector δ → P.modelLaw l b c H := by
  by_cases hg : 0 < g
  · obtain ⟨B,hB,hz⟩ := connection_cap n k M g hb hs
    have hB' := zero_lt_one.trans_le hB
    obtain ⟨d,hd',hr⟩ := Margins.all n B hd
    obtain ⟨K,hK,hrot⟩ := rotation_bounds n k M g b
    obtain ⟨C,η,hC,hη,hall⟩ := weightedConnection n B d (g/2) c hB' hd'
      (by positivity) hc
    let H := max (3*C*K) (LossPlan.budget n d B)
    have h₁ : 3*C*K ≤ H := le_max_left ..
    have hK' := zero_lt_one.trans_le hK
    have h₂ : C ≤ H := (show C ≤ 3*C*K by nlinarith).trans h₁
    refine ⟨H,hC.trans_le h₂,?_⟩
    filter_upwards [hrot,tau_small n k K hη,eventually_gt_atTop (0:ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with l hrot ht hl hh P hp hσ hm
    have ht' := (P.tau_bounds hl hh).1
    have he : 0 < 1/l := by positivity
    have hp' := he.trans_le ht'
    have htK : 1/l ≤ K * P.τ (1/l) := ht'.trans (le_mul_of_one_le_left hp'.le hK)
    have hu := (hz P hp hσ).2
    have hw := hr _ hu.2.1 hm.rev
    have hw' (x) : onIncoming (P.outgoing l x) (P.inward l) P.reversed d :=
      fun _ _ => hw _ _
    have hv := fun x hx => hp.side_valid (l := l) (τ := K * P.τ (1/l)) hB hb
      (x := x) hx (hrot P hp)
    have hpt (x) (hx : x ∈ Icc 0 b) : P.atPoint l x c C g (K*P.τ (1/l)) := by
      obtain ⟨h₃,h₄,h₅⟩ := hall _ _ _ _ _ he htK (hv x hx).1 (hv x hx).2 hu
      exact ⟨h₃,h₄ (fun _ _ _ _ => hw _ _),(h₅ (hw' x)).1 (ht P)⟩
    have h₀ : (0:ℝ) ∈ Icc 0 b := left_mem_Icc.mpr (zero_le_one.trans hb.le)
    have hcost : 3*C*(K*P.τ (1/l)) ≤ H*P.τ (1/l) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h₁ hp'.le
    refine ⟨hp.matched hB' hl hm.1 hu (hv 0 h₀).1 (hv 0 h₀).2 (hw' _) hd'
      (le_max_right ..),?_,?_⟩
    · intro x hx j hj
      exact (hp.point_volume (hpt x hx) htK hC hj).trans
        ((mul_le_mul_of_nonneg_right (show 2*C ≤ 3*C by linarith) (he.trans_le htK).le).trans hcost)
    intro v hn hE
    have hh' (x) (hx : x ∈ Icc 0 b) := hp.point_vector (hpt x hx) hn hE htK hC
    refine ⟨(hh' _ h₀).1,(hh' _ h₀).2.1.mono (div_le_div_of_nonneg_right h₂ hl.le),?_⟩
    intro x hx
    obtain ⟨y,hy,herr⟩ := (hh' x hx).2.2
    exact ⟨y,hy,herr.trans hcost⟩
  exact ⟨1,one_pos,Eventually.of_forall fun _ _ h => False.elim (hg h.gap_pos)⟩

end Passage
end Crossing
