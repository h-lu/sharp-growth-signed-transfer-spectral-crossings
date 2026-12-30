module

public import Proofs.SharpData
public import Proofs.Singular
public import Proofs.One

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Sharp
open Examples Perron Real
variable {m j : ℕ} {s K γ α ε a b x y C M d : ℝ} {u : ℝ → ℝ} {F : Path m}

theorem chord {g : ℕ → ℝ} (hj : j ∈ Ico 1 m)
    (h : ∀ i l : ℕ, i ≤ l → l < m → g (l+1) - g l ≤ g (i+1) - g i) :
    (m-j:ℝ)*g 1 + (j-1:ℝ)*g m ≤ (m-1:ℝ)*g j := by
  let δ := g (j+1) - g j
  have h1 (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ j) : (k-1:ℝ)*δ ≤ g k-g 1 := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have ht : δ ≤ g (k+1) - g k := h k j (by omega) hj.2
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have h2 (k : ℕ) (hk : j ≤ k) (hk' : k ≤ m) : g k-g j ≤ (k-j:ℝ)*δ := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have ht : g (k+1) - g k ≤ δ := h j k hk (by omega)
      rw [Nat.cast_succ]
      linarith [ih (by omega)]
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj.1
  have hjm : (j:ℝ) < m := by exact_mod_cast hj.2
  linarith [mul_le_mul_of_nonneg_left (h1 j hj.1 le_rfl) (sub_nonneg.mpr hjm.le),
    mul_le_mul_of_nonneg_left (h2 m hj.2.le le_rfl) (sub_nonneg.mpr hj1)]

theorem log_chord (B : Mat m) (hj : j ∈ Ico 1 m) (he : 0 < ε)
    (hv : ∀ k ≤ m, 0 < vol k B) :
    (m-j:ℝ) * (ε*log (vol 1 B)) + (j-1:ℝ) * (ε*log (vol m B)) ≤
      (m-1:ℝ) * (ε*log (vol j B)) := by
  have hh (k : ℕ) (hk : k < m) : vol (k+1) B = vol k B * sv B k := by
    rw [vol_product _ hk,Finset.prod_range_succ,← vol_product _ hk.le]
  have hp (k : ℕ) (hk : k < m) : 0 < sv B k := by
    have hz := hv (k+1) hk
    rw [hh k hk] at hz
    exact pos_of_mul_pos_right hz (hv k hk.le).le
  apply chord (g := fun k => ε*log (vol k B)) hj
  intro i l hil hl
  have hi := hil.trans_lt hl
  rw [hh i hi,hh l hl,log_mul (hv i hi.le).ne' (hp i hi).ne',
    log_mul (hv l hl.le).ne' (hp l hl).ne',mul_add,mul_add,add_sub_cancel_left,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left
    (log_le_log (hp l hl) ((Matrix.toEuclideanLin B).singularValues_antitone hil)) he.le

theorem S_le (hc : Continuous F) (hj : j ∈ Ico 1 m) (hab : a ≤ b) :
    S F j b a ≤ (j:ℝ) * S F 1 b a := by
  let _ : NeZero m := ⟨by have := hj.2;omega⟩
  unfold S
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
    (((continuous_sigma _ _).comp hc).intervalIntegrable _ _)
    ((((continuous_sigma _ _).comp hc).intervalIntegrable _ _).const_mul _)
  intro x _
  simp only [Function.comp_apply,sigma_one]
  exact sigma_le_top hj.2.le _

theorem top_zero (hc : Continuous F) (ht : ∀ t, (F t).trace = 0) (he : 0 < ε) (K : ℝ) :
    growth (drift F K) ε m 1 (-1) = 0 := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  rw [(exact_top hab (drift_cont hc K).integrableOn_Icc he _ (left_mem_Icc.mpr hab)
      _ (right_mem_Icc.mpr hab)).2]
  have hs (t) : sigma m (drift F K t) = K*t*m := by
    simp [sigma_top,drift,Matrix.trace_smul,ht]
  unfold S
  simp_rw [hs]
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
  ring


theorem level_le_growth (hc : Continuous F) (hm : 2 ≤ m) (he : 0 < ε)
    (hab : a ≤ b) : level F ε a (coord m 0) b ≤ growth F ε 1 b a := by
  have hn := norm_coord (show 0 < m by omega)
  have hp := radius_pos hab hc.integrableOn_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
    (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)) ε
  rw [growth,vol_first,level]
  apply mul_le_mul_of_nonneg_left _ he.le
  exact log_le_log hp (by simpa [hn,radius] using norm_act_le (U F ε b a) (coord m 0))

theorem growth_cmp (hc : Continuous F) (hj : j ∈ Ico 1 m) (he : 0 < ε)
    (hz : growth F ε m 1 (-1) = 0) (hp : 0 ≤ level F ε (-1) (coord m 0) 1) :
    level F ε (-1) (coord m 0) 1 ≤ (m-1:ℝ)*growth F ε j 1 (-1) := by
  have hab : (-1:ℝ) ≤ 1 := by norm_num
  have hv (k : ℕ) (hk : k ≤ m) := Propagation.vol_positive hab (hc.intervalIntegrable _ _) hk
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) ε
  have h := log_chord _ hj he hv
  change (m-j:ℝ)*growth F ε 1 1 (-1) + (j-1:ℝ)*growth F ε m 1 (-1) ≤ _ at h
  rw [hz,mul_zero,add_zero] at h
  have hjm : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj.2
  have h1 := level_le_growth hc (show 2 ≤ m by have := hj.1; have := hj.2;omega) he hab
  exact h1.trans ((le_mul_of_one_le_left (hp.trans h1) (by linarith : 1 ≤ (m-j:ℝ))).trans h)

def margin (m : ℕ) (γ α : ℝ) := γ - (m-1:ℝ)^2 * α

theorem sharp_all (hm : 2 ≤ m) (hc : Continuous F) (he : 0 < ε) (hd : 0 < d)
    (hz : growth F ε m 1 (-1) = 0) (hα : 0 ≤ α) (hC : 0 < C)
    (hε : (1+((m:ℝ)-1)^2)*C*ε ≤ margin m γ α*d)
    (hf : |level F ε (-1) (coord m 0) 1 - 2*γ*d| ≤ C*ε)
    (hg : |S F 1 1 (-1) - 2*α*d| ≤ C*ε) :
    ∀ j ∈ Ico 1 m, sharp F ε (margin m γ α/((m:ℝ)-1)) d j 1 (-1) := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ)-1 := by linarith
  have hcost := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (sq_nonneg ((m:ℝ)-1)) : (1:ℝ) ≤ 1+((m:ℝ)-1)^2)
    (show 0 ≤ C*ε by positivity)
  have ha : 0 ≤ (m-1:ℝ)^2*α*d := by positivity
  have hp : 0 ≤ level F ε (-1) (coord m 0) 1 := by
    unfold margin at hε
    linarith [(abs_le.mp hf).1,show 0 < C*ε by positivity]
  intro j hj
  have h1 := growth_cmp hc hj he hz hp
  have hj' : (j:ℝ) + 1 ≤ m := by exact_mod_cast hj.2
  have hu := (S_le hc hj (show (-1:ℝ) ≤ 1 by norm_num)).trans
    ((mul_le_mul_of_nonneg_left
      (show S F 1 1 (-1) ≤ 2*α*d+C*ε by linarith [(abs_le.mp hg).2]) (Nat.cast_nonneg j)).trans
        (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ m-1) (by positivity)))
  unfold sharp
  apply le_of_mul_le_mul_left _ hm0
  rw [← mul_assoc,mul_div_cancel₀ _ hm0.ne']
  unfold margin at *
  linarith [mul_le_mul_of_nonneg_left hu hm0.le,(abs_le.mp hf).1]

end Sharp
end Crossing
