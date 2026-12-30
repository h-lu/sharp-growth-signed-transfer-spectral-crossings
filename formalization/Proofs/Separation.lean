module

public import Proofs.ShortBlocks

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}

namespace BlockFlows
open Real
variable {E V : Path n}

variable {z R : ℝ}

theorem combine {f : ℝ → ℝ → ℝ} (he : 0 < ε) (hd : 0 < δ) (hm : 0 < μ)
    (hf : ∀ x t, 0 ≤ f x t) (hi : ∀ t, f t t = 1)
    (hp : ∀ t ∈ Icc c b, ∀ p ∈ Icc c b, ∀ x ∈ Icc c b, f x t ≤ f x p * f p t)
    (hs : ∀ t ∈ Icc c b, ∀ z ∈ Ioc (0:ℝ) 1, t+ε/δ*z ≤ b →
      f (t+ε/δ*z) t ≤ exp ((-2*μ*z+μ)/δ)) :
    intervalPairs c b fun x t => f x t ≤ exp (μ/δ)*exp (-μ*(x-t)/ε) := by
  intro t ht x hx
  have hpos : 0 < ε/δ := div_pos he hd
  obtain ⟨k,hk⟩ := exists_nat_ge ((x-t)/(ε/δ))
  rw [div_le_iff₀ hpos] at hk
  induction k generalizing t with
  | zero =>
    have h : x = t := by push_cast at hk; linarith [hx.1]
    rw [h,hi,sub_self,mul_zero,zero_div,exp_zero,mul_one]
    exact one_le_exp (by positivity)
  | succ k ih =>
    rcases hx.1.eq_or_lt with hh|hh
    · rw [hh,hi,sub_self,mul_zero,zero_div,exp_zero,mul_one]
      exact one_le_exp (by positivity)
    by_cases h : x-t ≤ ε/δ
    · let z := (x-t)/(ε/δ)
      have hz : z ∈ Ioc (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hh) hpos,(div_le_one hpos).mpr h⟩
      have hzx : t+ε/δ*z = x := by unfold z;rw [mul_div_cancel₀ _ hpos.ne'];ring
      have hw := hs t ht z hz (hzx.symm ▸ hx.2)
      rw [hzx] at hw
      refine hw.trans ?_
      rw [← exp_add,exp_le_exp]
      have hs' : μ/δ + -μ*(x-t)/ε = (μ-μ*z)/δ := by unfold z;field_simp;ring
      rw [hs']
      exact div_le_div_of_nonneg_right (by nlinarith [hz.1]) hd.le
    let p := t+ε/δ
    have hpx : p ≤ x := by unfold p;linarith
    have hm' : p ∈ Icc c b :=
      ⟨ht.1.trans (le_add_of_nonneg_right hpos.le),hpx.trans hx.2⟩
    have hw : f p t ≤ exp (-μ*(p-t)/ε) := by
      have h' := hs t ht 1 ⟨zero_lt_one,le_rfl⟩ (by rw [mul_one];exact hm'.2)
      rw [mul_one] at h'
      refine h'.trans_eq ?_
      congr 1
      unfold p
      field_simp
      ring
    have hq := ih p hm' ⟨hpx,hx.2⟩ (by unfold p;push_cast at hk;linarith)
    refine (hp _ ht _ hm' x ⟨ht.1.trans hx.1,hx.2⟩).trans
      ((mul_le_mul hq hw (hf _ _) (by positivity)).trans_eq ?_)
    rw [mul_assoc,← exp_add]
    ring_nf

def decay (G : Groups n) (A : Path n) (c b ε C μ : ℝ) : Prop :=
  intervalPairs c b fun x t => ∀ i < G.count, ∀ j < i,
    ratioNorm G A ε i j x t ≤ C*exp (-μ*(x-t)/ε)

theorem constants (n : ℕ) (M F : ℝ) (hK : 0 ≤ K) (hg : 0 < g) :
    ∃ C > (0:ℝ), nearZero fun ε =>
      ∀ (G : Groups n) (A P E : Path n) (a c b L : ℝ),
        separated G A a c b M L g → spectralFrame G A P c b F →
        ContinuousOn E (Icc c b) → (∀ y ∈ Icc c b, ‖E y‖ ≤ K*ε) →
        (∀ y ∈ Icc c b, G.diag (E y) = E y) →
        decay G (conjugated A P + E) c b ε C (g/2) := by
  by_cases hn : 0 < n
  · have hm := baseCost_pos M F
    obtain ⟨C,hC,hc⟩ := uniform_estimate n hm zero_le_one zero_lt_one (add_nonneg hm hK)
    have hh : 0 < g/2 := by positivity
    have ht : Tendsto (fun δ => 2*C*scale n 1 δ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (scale_tends hn zero_lt_one).const_mul (2*C)
    obtain ⟨δ,hδ,hδ',hu,hR⟩ := (near_pos.and
      ((eps_tends.eventually_lt_const zero_lt_one).and (hc.and (ht.eventually_lt_const hh)))).exists
    refine ⟨exp ((g/2)/δ),exp_pos _,?_⟩
    unfold nearZero
    filter_upwards [near_pos,eps_tends.eventually_lt_const (pow_pos hδ 2)] with ε he hs
    intro G A P E a c b L ha hp hE hb hd t ht x hx i hi j hj
    have hD (y) (hy : y ∈ Icc c b) :
        G.diag ((conjugated A P + E) y) = (conjugated A P + E) y := by
      rw [Pi.add_apply,Groups.diag_add,hp.diagonal hy,hd _ hy]
    have hB := (frame_reg ha hp).continuous.add hE
    refine combine (f := ratioNorm G (conjugated A P + E) ε i j) he hδ hh
      (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (ratio_self ha.groups hi (hj.trans hi) _ ε)
      (fun _ ht _ hp _ hx => ratio_product hB hD ht hp hx ε i j) ?_ t ht x hx
    intro s hS z hz hx
    have hw {k : ℕ} := short_blocks (i := k) ha hp hE hb hd hK he ⟨hδ,hδ'⟩ hs.le hu hC hz hS hx
    refine (mul_le_mul (hw hi).1 (hw (hj.trans hi)).2 (norm_nonneg _) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,← add_div]
    apply div_le_div_of_nonneg_right _ hδ.le
    linarith only [mul_le_mul_of_nonneg_left (spectral_gap ha hS hi hj) hz.1.le,hR]
  exact ⟨1,zero_lt_one,Eventually.of_forall fun _ _ _ _ _ _ _ _ _ ha =>
    False.elim (hn ha.groups.dim_pos)⟩

end BlockFlows
end Crossing
