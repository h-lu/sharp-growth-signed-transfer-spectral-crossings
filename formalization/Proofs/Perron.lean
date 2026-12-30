module

public import Proofs.Real

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Perron
open Matrix
variable {r : ℕ} {P : RMat r} {v w : Fin r → ℝ} {μ : ℝ}

def shift (i : Fin r) (k : ℕ) : Fin r :=
  ⟨(i.val+k)%r,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cycle (P : RMat r) : Prop :=
  ∀ v : Fin r → ℝ, 0 ≤ v → ∀ i : Fin r, v i + v (shift i 1) ≤ (P *ᵥ v) i

theorem cycle.incr (h : cycle P) (hv : 0 ≤ v) : v ≤ P *ᵥ v :=
  fun i => le_trans (le_add_of_nonneg_right (hv _)) (h _ hv i)

theorem cycle.mono (h : cycle P) : Monotone (fun v => P *ᵥ v) := by
  intro v w hle
  have ht := sub_nonneg.mpr hle
  have hh := ht.trans (h.incr ht)
  rw [mulVec_sub,sub_nonneg] at hh
  exact hh

theorem cycle.powers (h : cycle P) (hv : 0 ≤ v) :
    Monotone (fun k : ℕ => P^k *ᵥ v) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k with
  | zero => simpa using h.incr hv
  | succ k ih =>
    have hh := h.mono ih
    simp only [mulVec_mulVec, ← pow_succ'] at hh
    exact hh

theorem cycle.pos (h : cycle P) (hv : 0 ≤ v) (hne : v ≠ 0) (i : Fin r) :
    0 < (P^r *ᵥ v) i := by
  have hpow := h.powers hv
  have ht : ∀ (k : ℕ) (i : Fin r), v (shift i k) ≤ (P^k *ᵥ v) i := by
    intro k
    induction k with
    | zero => intro j; simp [shift, Nat.mod_eq_of_lt]
    | succ k ih =>
      intro j
      have hv' : 0 ≤ P^k *ᵥ v := hv.trans (by simpa using hpow (Nat.zero_le k))
      rw [pow_succ', ← mulVec_mulVec]
      refine le_trans ?_ (h _ hv' j)
      have hs : shift j (k+1) = shift (shift j 1) k := by
        ext
        simp only [shift,Nat.mod_add_mod]
        congr 1
        omega
      rw [hs]
      exact le_trans (ih _) (le_add_of_nonneg_left (hv' j))
  obtain ⟨j,hj⟩ : ∃ j, 0 < v j := by
    by_contra! hn
    exact hne (le_antisymm hn hv)
  obtain ⟨k,hk,hij⟩ : ∃ k ≤ r, shift i k = j := by
    by_cases hle : i.val ≤ j.val
    · refine ⟨j.val-i.val,by omega,Fin.ext ?_⟩
      simp [shift,Nat.add_sub_of_le hle, Nat.mod_eq_of_lt]
    · refine ⟨r+j.val-i.val,by omega,Fin.ext ?_⟩
      simp [shift,Nat.add_sub_of_le (show i.val ≤ r+j.val by omega), Nat.mod_eq_of_lt]
  rw [← hij] at hj
  exact (hj.trans_le (ht k i)).trans_le (hpow hk i)

theorem norm_bound (hv : 0 ≤ v) (hμ : 0 ≤ μ) (h : μ • v ≤ P *ᵥ v) (hne : v ≠ 0) :
    μ ≤ ‖LinearMap.toContinuousLinearMap P.mulVecLin‖ := by
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hne)
  refine le_trans ?_ ((LinearMap.toContinuousLinearMap P.mulVecLin).le_opNorm v)
  rw [← Real.norm_of_nonneg hμ, ← norm_smul]
  have hs := smul_nonneg hμ hv
  change _ ≤ ‖P *ᵥ v‖
  apply norm_le_norm_of_abs_le_abs
  rwa [abs_of_nonneg hs,abs_of_nonneg (hs.trans h)]


theorem cycle.maximal [NeZero r] (h : cycle P) :
    ∃ (w : Fin r → ℝ) (μ : ℝ), 0 ≤ w ∧ w ≠ 0 ∧ 2 ≤ μ ∧ μ • w ≤ P *ᵥ w ∧
    ∀ (v : Fin r → ℝ) (t : ℝ), 0 ≤ v → v ≠ 0 → 0 ≤ t → t • v ≤ P *ᵥ v → t ≤ μ := by
  let L := LinearMap.toContinuousLinearMap P.mulVecLin
  let S : Set ((Fin r → ℝ) × ℝ) := (Metric.sphere 0 1 ×ˢ Icc 0 ‖L‖) ∩
    {x | 0 ≤ x.1} ∩ {x | x.2 • x.1 ≤ L x.1}
  have hc : IsCompact S :=
    (((isCompact_sphere _ _).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const continuous_fst)).inter_right
        (isClosed_le (continuous_snd.smul continuous_fst) (L.continuous.comp continuous_fst))
  have feasible (v : Fin r → ℝ) (t : ℝ) (hv : 0 ≤ v) (hne : v ≠ 0)
      (ht : 0 ≤ t) (hle : t • v ≤ P *ᵥ v) : (‖v‖⁻¹ • v,t) ∈ S := by
    have hn := norm_pos_iff.mpr hne
    refine ⟨⟨⟨?_,ht,norm_bound hv ht hle hne⟩,smul_nonneg (by positivity) hv⟩,?_⟩
    · simp [norm_smul,hn.ne']
    · change t • ‖v‖⁻¹ • v ≤ P *ᵥ ‖v‖⁻¹ • v
      rw [smul_comm,mulVec_smul]
      exact smul_le_smul_of_nonneg_left hle (by positivity)
  have hi := feasible 1 2 zero_le_one one_ne_zero (by norm_num) (by
    intro i
    simpa [one_add_one_eq_two] using h 1 zero_le_one i)
  obtain ⟨⟨w,μ⟩,⟨⟨⟨hw,hμ,_⟩,hp⟩,hsub⟩,hm⟩ := hc.exists_isMaxOn
    ⟨_,hi⟩ (continuous_snd.continuousOn)
  have hn : w ≠ 0 := by
    simp at hw
    exact norm_ne_zero_iff.mp (by rw [hw];exact one_ne_zero)
  exact ⟨w,μ,hp,hn,hm hi,hsub,fun v t hv hv' ht hle => hm (feasible v t hv hv' ht hle)⟩

theorem cycle.eigen [NeZero r] (h : cycle P) :
    ∃ (v : Fin r → ℝ) (μ : ℝ), (∀ i, 0 < v i) ∧ 2 ≤ μ ∧ P *ᵥ v = μ • v := by
  obtain ⟨w,μ,hw,hw',hμ,hsub,hmax⟩ := h.maximal
  let v := P^r *ᵥ w
  have hv : ∀ i, 0 < v i := h.pos hw hw'
  have hn : v ≠ 0 := fun he => (hv 0).ne' (congrFun he _)
  refine ⟨v,μ,hv,hμ,?_⟩
  have hid : P *ᵥ v - μ • v = P^r *ᵥ (P *ᵥ w - μ • w) := by
    dsimp [v]
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,mulVec_mulVec,← pow_succ',← pow_succ]
  by_cases hz : P *ᵥ w - μ • w = 0
  · exact sub_eq_zero.mp (by rw [hid,hz,mulVec_zero])
  have hp := h.pos (sub_nonneg.mpr hsub) hz
  rw [← hid] at hp
  let f := fun i => (P *ᵥ v - μ • v) i / v i
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hf : 0 < f j := div_pos (hp j) (hv j)
  exfalso
  apply (lt_add_of_pos_right μ hf).not_ge
  apply hmax v _ (fun i => (hv i).le) hn (by linarith)
  intro i
  have hl := (le_div_iff₀ (hv i)).mp (hj i (Finset.mem_univ _))
  change f j * v i ≤ (P *ᵥ v) i - μ * v i at hl
  change (μ + f j) * v i ≤ (P *ᵥ v) i
  linarith

end Perron
end Crossing
