module

public import Proofs.Fixed
public import Proofs.Disk
public import Proofs.Degree

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {a b δ ε d L : ℝ}

namespace Mesh

def grid (a b δ : ℝ) : Mesh :=
  let N := ⌈(b-a)/δ⌉₊
  ⟨N,fun i => a + i*((b-a)/(N:ℝ))⟩

theorem grid_spec (hab : a ≤ b) (hδ : 0 < δ) :
    (grid a b δ).onInterval a b ∧ (grid a b δ).fine δ ∧
    ((grid a b δ).cells:ℝ) ≤ (b-a)/δ + 1 := by
  rcases hab.eq_or_lt with he|he
  · subst b
    simp [grid,onInterval,fine]
  let N := ⌈(b-a)/δ⌉₊
  have h0 := div_pos (sub_pos.mpr he) hδ
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr h0)
  have hf : (b-a)/(N:ℝ) ≤ δ := by
    rw [div_le_iff₀ hn,mul_comm]
    exact (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hp := div_pos (sub_pos.mpr he) hn
  have ht : ∀ i, (grid a b δ).cut (i+1) - (grid a b δ).cut i = (b-a)/(N:ℝ) := by
    intro i
    simp only [grid,N,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨⟨by simp [grid],?_,fun i _ => sub_pos.mp ((ht i).symm ▸ hp)⟩,
    fun i _ => (ht i).trans_le hf,(Nat.ceil_lt_add_one h0.le).le⟩
  change a + (N:ℝ)*((b-a)/(N:ℝ)) = b
  rw [mul_div_cancel₀ _ hn.ne',add_sub_cancel]

theorem count_grid (hab : a ≤ b) (hl : b-a ≤ L) (hδ : 0 < δ)
    (he : 0 < ε) (hd : ε ≤ d) :
    ((grid a b (δ*ε/d)).cells:ℝ) ≤ (L/δ+1)*d/ε := by
  have hd' := he.trans_le hd
  apply (grid_spec hab (by positivity : 0 < δ*ε/d)).2.2.trans
  calc
    _ ≤ L/(δ*ε/d) + d/ε :=
      add_le_add (div_le_div_of_nonneg_right hl (by positivity)) ((one_le_div he).mpr hd)
    _ = _ := by field_simp

end Mesh

theorem upper.mono {n : ℕ} {A : Path n} {K C : ℝ}
    (h : upper A ε a b K d) (hd : 0 ≤ d) (hk : K ≤ C) : upper A ε a b C d := by
  intro j hj t ht x hx
  exact (h j hj t ht x hx).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hk hd) _)

theorem small_scale {d : ℝ → ℝ} (hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 0))
    (h : nearZero fun ε => ε ≤ d ε) :
    nearZero fun ε => 0 < ε ∧ ε ≤ d ε ∧ 2 ≤ 1/d ε := by
  unfold nearZero
  filter_upwards [near_pos,h,hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with ε he h₁ h₂
  exact ⟨he,h₁,(le_div_iff₀ (he.trans_le h₁)).mpr (by linarith [show d ε < 1/2 from h₂])⟩

end Crossing
