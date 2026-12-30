module

public import Proofs.VolumeRatio

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement

open Terminal.data

theorem small_constant (C : ℝ) : nearZero fun ε => C*ε ≤ 1/2 := by
  have hh : Tendsto (fun ε => C*ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by simpa using eps_tends.const_mul C
  exact hh.eventually (ge_mem_nhds (by norm_num))

theorem terminalRecovery (n : ℕ) (M L g F H₀ : ℝ) :
    ∃ (C μ cₛ : ℝ), 0 < C ∧ 0 < μ ∧ 0 < cₛ ∧ nearZero fun ε =>
      ∀ T : Terminal n, T.ε = ε → T.data M L g F H₀ →
        T.factorization C μ ∧ T.rowIdentity ∧
        ∀ W : ℕ → ℝ, T.majorizes W → T.recovery W C μ cₛ := by
  obtain ⟨K,μ,s,hK,hm,hs,h⟩ := terminal_control n M L g F H₀
  have hk := one_pos.trans_le hK
  let C := max (max K (vectorCost n F H₀ K)) (max (orderCost n K) (2*ratioCost n F L H₀ K))
  have hcK : K ≤ C := le_max_of_le_left (le_max_left ..)
  have hcv : vectorCost n F H₀ K ≤ C := le_max_of_le_left (le_max_right ..)
  have hco : orderCost n K ≤ C := le_max_of_le_right (le_max_left ..)
  have hcr : 2*ratioCost n F L H₀ K ≤ C := le_max_of_le_right (le_max_right ..)
  have hc := hk.trans_le hcK
  let cₛ := min s ((1/2)/(C*K))
  have hcs : 0 < cₛ := lt_min hs (div_pos (by norm_num) (mul_pos hc hk))
  refine ⟨C,μ,cₛ,hc,hm,hcs,?_⟩
  unfold nearZero at *
  filter_upwards [h,small_constant C] with ε he hε
  intro T ht hd
  subst ε
  obtain ⟨hf,hr,hu⟩ := he.2.2 T rfl hd
  have hp := he.1.1
  have hsm := he.2.1
  refine ⟨hf.mono hcK,hr,?_⟩
  intro W hw
  refine ⟨fun x hx => hd.united hr hsm hx,?_⟩
  intro o
  obtain ⟨hdc,hc₀⟩ := hu W hw o
  refine ⟨hd.decay_mono hdc hcK,?_,?_⟩
  · intro hh x hx
    exact hd.recover_vectors hp hr hsm hk (hc₀ (hh.mono (min_le_left ..))) hx hcv
  intro p hp' hq x hx
  have hx' : x ∈ Icc T.c T.b := ⟨hp'.1.trans hx.1,hx.2⟩
  have hh := hc₀ (Or.inr ⟨p,hp',hq.trans (min_le_left ..)⟩)
  have hl : C * T.Q o W x ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left (hd.Q_after hp hk hm hdc hp' hx) hc.le).trans
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos hc hk)).mp (hq.trans (min_le_right ..))
  exact ⟨hd.ratio_result hp hsm hx' hk hh hdc hm hcr (by rw [mul_add];linarith),
    hd.ordered hp hr hsm hk hh hx' hco (by linarith)⟩

end Crossing

