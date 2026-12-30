module

public import Proofs.Center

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

theorem choose_cluster (hn : m ≤ n) (hb : diskCap m ρ B) (hu : labels B u) (z : ℂ) :
    ∃ S : Finset (Fin n), S.card = m ∧ ∀ i ∈ Sᶜ, ρ ≤ ‖z-u i‖ := by
  let T := Finset.univ.filter (fun i => ‖u i-z‖ ≤ ρ)
  have ht : T.card ≤ m := by
    have h := hb z
    rw [← hu,Multiset.filter_map,Multiset.card_map,← Finset.filter_val] at h
    exact h
  obtain ⟨S,hs,he⟩ := Finset.exists_superset_card_eq ht (by simpa using hn)
  refine ⟨S,he,fun i hi => ?_⟩
  rw [norm_sub_rev]
  exact le_of_not_ge fun h => Finset.mem_compl.mp hi (hs (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h⟩))

theorem prod_floor (S : Finset (Fin n)) (v : Fin n → ℝ) (h : 0 ≤ δ)
    (hv : ∀ i ∈ S, δ ≤ v i) : δ^S.card ≤ ∏ i ∈ S, v i := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => h) hv

theorem prod_ceiling (S : Finset (Fin n)) (v : Fin n → ℝ)
    (h : ∀ i ∈ S, 0 ≤ v i) (hv : ∀ i ∈ S, v i ≤ δ) :
    (∏ i ∈ S, v i) ≤ δ^S.card := by
  rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ h hv

theorem det_floor (he : 0 < η) (hr : 0 < ρ) (hu : labels B u)
    (ha : away B z η) (hS : S.card = m) (hx : ∀ i ∈ Sᶜ, ρ ≤ ‖z-u i‖)
    {i : Fin n} (hi : i ∈ S) :
    η^(m-1)*‖z-u i‖ ≤ (1/ρ^(n-m))*‖detAt (B,z)‖ := by
  rw [detAt_eq hu,factors,norm_prod, ← S.prod_mul_prod_compl, ← S.mul_prod_erase _ hi,
    one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm (η^(m-1))]
  have h1 := prod_floor (S.erase i) (fun j => ‖z-u j‖) he.le
    (fun j _ => ha _ (hu.mem j))
  have h2 := prod_floor Sᶜ _ hr.le hx
  rw [Finset.card_erase_of_mem hi,hS] at h1
  rw [Finset.card_compl,Fintype.card_fin,hS] at h2
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
    (by positivity) (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))

def valueBound (n m : ℕ) (M L : ℝ) :=
  (L+1)^m * (L*(M+M)+(M+M))^(n-m)

theorem det_ceiling (hu : labels B u) (hB : ‖B‖ ≤ M) (hz : ‖z‖ ≤ M)
    (hS : S.card = m) (hs : ∀ i ∈ S, ‖z-u i‖ ≤ δ) (hd : δ ≤ M+M)
    (hL : 0 < L) {w : ℂ} (hw : ‖z-w‖ ≤ L*δ) :
    ‖detAt (B,w)‖ ≤ valueBound n m M L * δ^m := by
  have h : ∀ i, ‖w-u i‖ ≤ L*δ + ‖z-u i‖ := by
    intro i
    rw [norm_sub_rev] at hw
    exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (add_le_add_left hw _)
  have h1 : (∏ i ∈ S, ‖w-u i‖) ≤ ((L+1)*δ)^S.card := by
    apply prod_ceiling _ _ (fun _ _ => norm_nonneg _)
    intro i hi
    rw [add_mul,one_mul]
    exact (h i).trans (add_le_add_right (hs i hi) _)
  have h2 : (∏ i ∈ Sᶜ, ‖w-u i‖) ≤ (L*(M+M)+(M+M))^Sᶜ.card := by
    apply prod_ceiling _ _ (fun _ _ => norm_nonneg _)
    intro i _
    exact (h i).trans (add_le_add (mul_le_mul_of_nonneg_left hd hL.le)
      ((norm_sub_le _ _).trans (add_le_add hz ((norm_le_pi_norm _ _).trans
        (hu.norm_le.trans hB)))))
  rw [detAt_eq hu,factors,norm_prod,← S.prod_mul_prod_compl]
  apply (mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    ((Finset.prod_nonneg fun _ _ => norm_nonneg _).trans h1)).trans_eq
  rw [Finset.card_compl,Fintype.card_fin,hS,mul_pow,valueBound,mul_right_comm]


def scalar (c : Mat n → ℂ) (B : Mat n) := detAt (B,c B)

theorem scalar_smooth {c : Mat n → ℂ} (hc : ContDiff ℝ 2 c) : ContDiff ℝ 2 (scalar c) :=
  (((detAt_smooth n).of_le (le_top : (2:WithTop ℕ∞) ≤ ⊤)).restrict_scalars ℝ).comp
    (contDiff_id.prodMk hc)

def geometry (B : Mat n) (z : ℂ) (m : ℕ) (η δ K : ℝ) (c : Mat n → ℂ) : Prop :=
  η ≤ δ ∧ ‖z - c B‖ ≤ K*δ ∧ ‖jet detAt 1 (B,z)‖ ≤ K*δ ∧
  ‖scalar c B‖ ≤ K*δ^m ∧ η^(m-1)*δ ≤ K*‖detAt (B,z)‖

theorem geometry_exists (n m : ℕ) (M : ℝ) (hm : 1 < m) (hn : m ≤ n) (hr : 0 < ρ) :
    ∃ (T : Finset (Mat n → ℂ)) (K : ℝ), 1 ≤ K ∧ (∀ c ∈ T, ContDiff ℝ 2 c) ∧
      ∀ {B : Mat n} {z : ℂ} {η : ℝ}, Good m M ρ B → ‖z‖ ≤ M → 0 < η → away B z η →
        ∃ c ∈ T, ∃ δ, geometry B z m η δ K c := by
  obtain ⟨T,L,hL,hc,hh⟩ := centers n M hr
  obtain ⟨J,hJ,h⟩ := jet_control n 1 M
  let K := max L (max J (max (valueBound n m M L) (1/ρ^(n-m))))
  have hk : L ≤ K ∧ J ≤ K ∧ valueBound n m M L ≤ K ∧ 1/ρ^(n-m) ≤ K := by
    have he := le_refl K
    conv_lhs at he => unfold K
    simpa only [max_le_iff] using he
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hk
  refine ⟨T,K,hL.trans h₁,hc,?_⟩
  intro B z η hb hz he ha
  obtain ⟨u,hu⟩ := labels_exists B
  obtain ⟨S,hS,hx⟩ := choose_cluster hn hb.2 hu z
  obtain ⟨i,hi,hδ⟩ := S.exists_max_image (fun i => ‖z-u i‖)
    (Finset.card_pos.mp (by omega))
  have hd := norm_nonneg (z-u i)
  have hd' := (norm_sub_le z (u i)).trans
    (add_le_add hz ((norm_le_pi_norm u _).trans (hu.norm_le.trans hb.1)))
  obtain ⟨c,hc',hL'⟩ := hh hu hb.1 hz (by omega : 1 ≤ S.card) hd hδ hx
  refine ⟨c,hc',_,ha _ (hu.mem i), hL'.trans (mul_le_mul_of_nonneg_right h₁ hd),
    (h hu hb.1 hz (by omega : 1 < S.card) hd hδ).trans (mul_le_mul_of_nonneg_right h₂ hd),
    (det_ceiling hu hb.1 hz hS hδ hd' (zero_lt_one.trans_le hL) hL').trans
      (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hd _)),?_⟩
  exact (det_floor he hr hu ha hS hx hi).trans (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))

end Cluster
end Crossing
