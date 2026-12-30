module

public import Proofs.Increment

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Cluster
open Adapt Metric
variable {n m k : ℕ} {B X Y : Mat n} {S : Finset (Fin n)} {u : Fin n → ℂ} {z : ℂ}
  {M ρ L K δ η d : ℝ}

def Small (T : Finset (Mat n → ℂ)) (m : ℕ) (d : ℝ) (B X : Mat n) :=
  ∀ c ∈ T, ∀ K ≥ (1:ℝ), ∀ δ ≥ d, ‖scalar c B‖ ≤ K*δ^m →
    ‖scalar c X-scalar c B‖ ≤ (K+1)*d^(m-1)*δ

def Compare (B Y : Mat n) (M η C : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ M + spread n → away B z η →
    ‖detAt (Y,z)‖ ≤ C * ‖detAt (B,z)‖

variable {R C J : ℝ} {ζ : ℂ}

theorem scaled_power (hm : 1 < m) (hd : 0 < d) (hR : 1 ≤ R) (hζ : ‖ζ‖ ≤ R) :
    ‖ζ‖ * d^(m-1) ≤ (R*d)^(m-1) := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (hζ.trans (le_self_pow₀ hR (by omega))) (by positivity)

theorem scaled_norm (hm : 1 < m) (hd : 0 < d) (hR : 1 ≤ R) (hζ : ‖ζ‖ ≤ R)
    (hs : ‖X-B‖ ≤ K*d^(m-1)) :
    ‖B + ζ • (X-B) - B‖ ≤ K*(R*d)^(m-1) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hs) (by positivity)
  rw [add_sub_cancel_left,norm_smul]
  apply (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scaled_power hm hd hR hζ) hK

theorem use_geometry {T : Finset (Mat n → ℂ)} {c : Mat n → ℂ}
    (hm : 1 < m) (hK : 1 ≤ K) (hj : 1 ≤ J) (hl : 0 < L)
    (ht : TaylorBound n (max M J) L)
    (hB : ‖B‖ ≤ M) (hX : ‖X‖ ≤ M) (hz : ‖z‖ ≤ M)
    (hd : 0 < d) (hR : R ∈ Icc 2 (1/d)) (hζ : ‖ζ‖ ≤ R)
    (hY : ‖B + ζ • (X-B)‖ ≤ M) (hx : ‖X-B‖ ≤ d^(m-1))
    (hf : Small T m d B X) (hct : c ∈ T) (hc : Controlled M J c)
    (hg : geometry B z m (R*d) δ K c) :
    ‖detAt (B + ζ • (X-B),z)‖ ≤
      (1 + (firstCost (K+1) J K L + L)*K) * ‖detAt (B,z)‖ := by
  obtain ⟨hη,hle,hr⟩ := Propagation.Fixed.scale_facts hd hR
  obtain ⟨hδ,h1,h2,h3,h4⟩ := hg
  have ht' := (pow_le_of_le_one hη.1.le hη.2 (by omega : m-1 ≠ 0)).trans hδ
  have hd' := (pow_le_pow_left₀ hd.le hle (m-1)).trans ht'
  have hw := hf c hct K hK δ (hle.trans hδ) h3
  have hs := slope_bound ht hl hj hc hB hX hz hd' hx hw h1 h2
  have hC : 0 < firstCost (K+1) J K L := by
    have := zero_lt_one.trans_le hK
    have := zero_lt_one.trans_le hj
    unfold firstCost
    positivity
  have hs' : ‖ζ‖*‖slope B z (X-B,0)‖ ≤ firstCost (K+1) J K L * (R*d)^(m-1)*δ := by
    apply (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans
    rw [← mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (scaled_power hm hd hr hζ) hC.le) (hη.1.le.trans hδ)
  have hy := (mul_le_mul_of_nonneg_left hx (norm_nonneg ζ)).trans (scaled_power hm hd hr hζ)
  apply (det_change ht hl (hB.trans (le_max_left _ _)) (hY.trans (le_max_left _ _))
    (hz.trans (le_max_left _ _)) hy ht' hs').trans
  rw [add_mul 1,one_mul,mul_assoc (firstCost _ _ _ _ + L),mul_assoc (firstCost _ _ _ _ + L)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h4 (add_pos hC hl).le) _


structure Tests (n m : ℕ) (M ρ : ℝ) where
  T : Finset (Mat n → ℂ)
  C : ℝ
  pos : 0 < C
  smooth : ∀ c ∈ T, ContDiff ℝ 2 c
  compare : ∀ {B X : Mat n} {d R : ℝ} {ζ : ℂ}, Good m M ρ B → ‖X‖ ≤ M →
    0 < d → R ∈ Icc 2 (1/d) → ‖ζ‖ ≤ R → ‖B + ζ • (X-B)‖ ≤ M+1 →
    ‖X-B‖ ≤ d^(m-1) → Small T m d B X →
    Compare B (B + ζ • (X-B)) M (R*d) C

theorem tests_exist (n m : ℕ) (M : ℝ) (hr : 0 < ρ) (hm : 1 < m) (hn : m ≤ n) :
    Nonempty (Tests n m M ρ) := by
  let H := max (M + spread n) (M+1)
  have h₁ : M+1 ≤ H := le_max_right _ _
  have h₂ : M ≤ H := (le_add_of_nonneg_right zero_le_one).trans h₁
  obtain ⟨T,K,hK,hT,h⟩ := geometry_exists n m H hm hn hr
  obtain ⟨J,hJ,hc⟩ := common_control H T hT
  obtain ⟨L,hL,ht⟩ := taylor_bound n (max H J)
  let C := 1 + (firstCost (K+1) J K L + L)*K
  have hp : 0 < C := by
    have := zero_lt_one.trans_le hK
    have := zero_lt_one.trans_le hJ
    unfold C firstCost
    positivity
  refine ⟨⟨T,C,hp,hT,?_⟩⟩
  intro B X d R ζ hB hX hd hR hζ hY hx hf z hz ha
  have hB' := hB.1.trans h₂
  have hz' : ‖z‖ ≤ H := hz.trans (le_max_left _ _)
  obtain ⟨c,hct,δ,hg⟩ := h ⟨hB',hB.2⟩ hz' (Propagation.Fixed.scale_facts hd hR).1.1 ha
  exact use_geometry hm hK hJ hL ht hB' (hX.trans h₂) hz' hd hR hζ (hY.trans h₁)
    hx hf hct (hc _ hct) hg

end Cluster
end Crossing
