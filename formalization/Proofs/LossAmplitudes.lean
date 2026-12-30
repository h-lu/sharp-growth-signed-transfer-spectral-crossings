module

public import Proofs.Prescribe

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

namespace LossPlan
variable {L : ℕ → EReal}

def rowCost (n : ℕ) (δ B : ℝ) := (n+1 : ℝ)*width n δ + B*2

theorem prescribed_rows (hg : G.valid) (hp : 0 < J.card) (he : 0 < ε) (hd : 0 < δ)
    (hb : 0 < B) (hz : invBound Z B)
    (h : ∀ i ≤ G.reach J.card, maximalRank Z (G.headRows i) J δ)
    (hL : decreasingLosses (G.reach J.card) L) :
    ∃ z : Vec n, supported J z ∧ (realMat Z → realVec z) ∧ 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧
      ∀ i ≤ G.reach J.card, width n δ * amp ε (L i) ≤ ‖act (rows Z (G.headRows i)) z‖ ∧
        ‖act (rows Z (G.headRows i)) z‖ ≤ rowCost n δ B * amp ε (L i) := by
  obtain ⟨z,hs,hr,hl,hu,ha⟩ := prescribe hg hp he hd h hL
  have hw := width_pos n hd
  have ht := hg.reached (show J.card ≤ n by simpa using Finset.card_le_univ J)
  refine ⟨z,hs,hr,hl,hu,?_⟩
  intro i hi
  rcases hi.eq_or_lt with rfl|hi
  · have heq : amp ε (L (G.reach J.card)) = 1 := by simp [hL.1,amp]
    rw [heq,mul_one,mul_one]
    constructor
    · have hm := (h _ le_rfl).tall hd ht.2 (restrictVec z J)
      rw [hs.norm_restrict,act_rect Z _ hs] at hm
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl hd.le).trans hm)
      unfold width
      rw [← div_eq_mul_one_div]
      exact div_le_div_of_nonneg_left hd.le (by positivity)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (act_rows_le ..).trans ((hz.upper _).trans
      ((mul_le_mul_of_nonneg_left hu hb.le).trans (le_add_of_nonneg_left (by positivity))))
  have hk (k : Fin n) (hki : G.group k ≤ i) :
      ‖act Z z k‖ = width n δ * amp ε (L (G.group k)) := by
    rw [ha k (hki.trans_lt hi),Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hw.le (amp_nonneg _ _))]
  constructor
  · obtain ⟨k,hk'⟩ := hg.2.2.2 i (hi.trans ht.1)
    have h' := PiLp.norm_apply_le (act (rows Z (G.headRows i)) z) ⟨k,Groups.mem_head.mpr hk'.le⟩
    change ‖act Z z k‖ ≤ _ at h'
    rwa [hk k hk'.le,hk'] at h'
  refine (norm_vec_from_entries (mul_nonneg hw.le (amp_nonneg ε (L i)))
    (v := act (rows Z (G.headRows i)) z) ?_).trans ?_
  · intro k
    have hi' := Groups.mem_head.mp k.property
    change ‖act Z z k.val‖ ≤ _
    rw [hk k.val hi']
    exact mul_le_mul_of_nonneg_left (amp_mono he hL hi.le hi') hw.le
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (amp_nonneg _ _)
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right (add_le_add_left
    (show ((G.headRows i).card : ℝ) ≤ n by exact_mod_cast G.q_le i) 1) hw.le).trans
    (le_add_of_nonneg_right (by positivity))

def lower (n : ℕ) (δ B : ℝ) := width n δ / (2*B)
def upper (n : ℕ) (δ B : ℝ) := B*(rowCost n δ B * 2)

theorem distance_bounds (hb : 0 < B) (hz : invBound Z B) (hl : 1/2 ≤ ‖z‖)
    (hu : ‖z‖ ≤ 2) (h₁ : width n δ * a ≤ ‖act (rows Z (G.headRows i)) z‖)
    (h₂ : ‖act (rows Z (G.headRows i)) z‖ ≤ rowCost n δ B * a) :
    lower n δ B * a ≤ kernelDistance G Z z i ∧ kernelDistance G Z z i ≤ upper n δ B * a := by
  have hp : 0 < ‖z‖ := by linarith
  constructor
  · rw [lower,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*B),mul_comm _ (2*B),mul_assoc]
    have h := kerRows.inf_lower hz hb (unit z) (G.headRows i)
    rw [norm_act_unit,div_le_iff₀ hp] at h
    refine h₁.trans (h.trans ?_)
    rw [mul_comm (B*_)]
    exact mul_le_mul_of_nonneg_right hu (mul_nonneg hb.le Metric.infDist_nonneg)
  apply (kerRows.inf_upper hz (unit z) (G.headRows i)).trans
  rw [norm_act_unit,upper,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [div_le_iff₀ hp]
  apply h₂.trans
  rw [mul_right_comm (rowCost ..) 2 a,mul_assoc]
  exact le_mul_of_one_le_right ((norm_nonneg _).trans h₂) (by linarith)

end LossPlan
end Crossing

