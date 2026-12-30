module

public import Proofs.RealPreimage
public import Proofs.PrefixCut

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

def amp (ε : ℝ) (x : EReal) : ℝ := if x = ⊤ then 0 else exp (-x.toReal/ε)

@[simp] theorem amp_top (ε : ℝ) : amp ε ⊤ = 0 := by simp [amp]
@[simp] theorem amp_real (ε x : ℝ) : amp ε (x : EReal) = exp (-x/ε) := by simp [amp]
theorem amp_nonneg (ε : ℝ) (x : EReal) : 0 ≤ amp ε x := by unfold amp;split <;> positivity

theorem amp_mono (he : 0 < ε) (hL : decreasingLosses m L) (hi : i ≤ m) (hj : j ≤ i) :
    amp ε (L j) ≤ amp ε (L i) := by
  have h := (hL.2 i hi).2 j hj
  rcases hL.entry (hj.trans hi) with h'|⟨w,_,hw⟩
  · rw [h',amp_top];exact amp_nonneg _ _
  rcases hL.entry hi with h'|⟨u,_,hu⟩
  · rw [h',hw] at h
    exact False.elim ((EReal.coe_lt_top _).not_ge h)
  rw [hw,hu,EReal.coe_le_coe_iff] at h
  rw [hw,hu,amp_real,amp_real]
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) he.le)

theorem amp_one (he : 0 < ε) (hL : decreasingLosses m L) (hi : i ≤ m) : amp ε (L i) ≤ 1 := by
  have hh := amp_mono he hL le_rfl hi
  simpa [hL.1,amp] using hh

def width (n : ℕ) (δ : ℝ) : ℝ := δ/(2*(n+1 : ℝ))
theorem width_pos (n : ℕ) (hd : 0 < δ) : 0 < width n δ := by unfold width;positivity

theorem before_rank (h : ∀ i ≤ m, maximalRank Z (G.headRows i) J δ) :
    maximalRank Z (G.before m) J δ := by
  cases m with
  | zero => rw [Groups.before_zero];exact maximalRank.empty_left _ _ _
  | succ m => exact h m (Nat.le_succ _)

theorem strict_before (hg : G.valid) (hp : 0 < J.card) :
    (G.before (G.reach J.card)).card < J.card := by
  have hi := (hg.reached (show J.card ≤ n by simpa using Finset.card_le_univ J)).1
  generalize he : G.reach J.card = i at *
  cases i with
  | zero => simpa using hp
  | succ i => exact Groups.below_reach (Nat.lt_of_succ_lt hi) (show i < G.reach J.card by omega)

theorem prescribe (hg : G.valid) (hp : 0 < J.card) (he : 0 < ε) (hd : 0 < δ)
    (h : ∀ i ≤ G.reach J.card, maximalRank Z (G.headRows i) J δ)
    (hL : decreasingLosses (G.reach J.card) L) :
    ∃ z : Vec n, supported J z ∧ (realMat Z → realVec z) ∧ 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 ∧
      ∀ k : Fin n, G.group k < G.reach J.card →
        act Z z k = ((width n δ * amp ε (L (G.group k)) : ℝ) : ℂ) := by
  let I := G.before (G.reach J.card)
  let y : Vect I := WithLp.toLp 2 fun k => ((width n δ * amp ε (L (G.group k.val)) : ℝ) : ℂ)
  have hw := width_pos n hd
  have hy : ‖y‖ ≤ δ/2 := by
    refine (norm_vec_from_entries hw.le (v := y) ?_).trans ?_
    · intro k
      change ‖((width n δ * amp ε (L (G.group k.val)) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg hw.le (amp_nonneg _ _))]
      exact mul_le_of_le_one_right hw.le (amp_one he hL (Groups.mem_before.mp k.property).le)
    have hi : Fintype.card I ≤ n := by simpa using Finset.card_le_univ I
    refine le_trans (mul_le_mul_of_nonneg_right (add_le_add_left
      (show (Fintype.card I : ℝ) ≤ n by exact_mod_cast hi) 1) hw.le) ?_
    unfold width
    exact le_of_eq (by field_simp)
  have hi := strict_before hg hp
  obtain ⟨u,hu,hu',hu'',hur⟩ := (before_rank h).real_solve hd hi.le y (fun _ => rfl)
  obtain ⟨v,hv,hv',hv'',hvr⟩ := real_kernel_vector Z hi
  have hn : ‖u‖ ≤ 1/2 := by apply le_of_mul_le_mul_left _ hd;linarith
  refine ⟨v+u,hv'.add hu,fun hz => (hvr hz).add (hur hz),?_,?_,?_⟩
  · have h' := norm_le_norm_sub_add v (v+u)
    rw [sub_add_cancel_left,norm_neg] at h'
    linarith
  · exact (norm_add_le _ _).trans (by linarith)
  intro k hk
  have hk' := Groups.mem_before.mpr hk
  have ha := kerRows.mem.mp hv'' k hk'
  have hb := congrArg (fun a : Vect I => a ⟨k,hk'⟩) hu'
  rw [act,map_add,← act,← act,PiLp.add_apply,ha,zero_add]
  exact hb

end LossPlan
end Crossing

