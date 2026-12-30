module

public import Proofs.RowIdentity

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

open Matrix
variable {n i j k q : ℕ} {G : Groups n} {I J : Rows n} {X Y V Z : Mat n}
  {r u v a K : ℝ}

namespace Replacement

def overhead (n : ℕ) := 1 + ∑ I : Rows n, (‖ofEntries I (Fin n)‖ + ‖ofEntries (Fin n) I‖ +
    ∑ J : Rows n, ‖ofEntries I J‖)

theorem overhead_pos (n : ℕ) : 0 < overhead n := by unfold overhead;positivity

theorem costs (I J : Rows n) :
    ‖ofEntries I (Fin n)‖ ≤ overhead n ∧ ‖ofEntries (Fin n) I‖ ≤ overhead n ∧
    ‖ofEntries I J‖ ≤ overhead n := by
  have h := Finset.single_le_sum
    (f := fun I : Rows n => ‖ofEntries I (Fin n)‖ + ‖ofEntries (Fin n) I‖ +
      ∑ J : Rows n, ‖ofEntries I J‖) (fun _ _ => by positivity) (Finset.mem_univ I)
  have h' := Finset.single_le_sum (f := fun J : Rows n => ‖ofEntries I J‖)
    (fun _ _ => by positivity) (Finset.mem_univ J)
  unfold overhead
  have h₁ := norm_nonneg (ofEntries I (Fin n))
  have h₂ := norm_nonneg (ofEntries (Fin n) I)
  have h₃ := norm_nonneg (ofEntries I J)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem norm_bound {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (hc : ‖ofEntries ι κ‖ ≤ K)
    (hr : 0 ≤ r) (ha : ∀ i j, ‖A i j‖ ≤ r) : ‖A‖ ≤ K * r := by
  have hK := (norm_nonneg (ofEntries ι κ)).trans hc
  have h : ‖fun i j => A i j‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hr).mpr (ha i)
  exact ((ofEntries ι κ).le_opNorm _).trans (mul_le_mul hc h (norm_nonneg _) hK)

theorem gram_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Mat n)
    (f : ι → Fin n) (hf : Function.Injective f) :
    ‖(X.submatrix f id * (X.submatrix f id)ᴴ).det‖ ≤ (vol (Fintype.card ι) X)^2 := by
  classical
  let I := (Set.range f).toFinset
  let e : ι ≃ I := (Equiv.ofInjective f hf).trans
    (Equiv.subtypeEquivRight fun x => (Set.mem_toFinset (s := Set.range f)).symm)
  have he : X.submatrix f id * (X.submatrix f id)ᴴ =
      (rows X I * (rows X I)ᴴ).submatrix e e := rfl
  have hi : Fintype.card ι = I.card := (Fintype.card_congr e).trans (Fintype.card_coe _)
  rw [he,det_submatrix_equiv_self,hi]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (prefix_le X I) 2
  rwa [Real.sq_sqrt (norm_nonneg _)] at h

def projection (X : Mat n) (I : Rows n) := pseudo (rows X I) * rows X I

def factor (X : Mat n) (I : Rows n) := X * pseudo (rows X I)

def rem (X : Mat n) (I : Rows n) := X * (1 - projection X I)

theorem estimates (hX : X.det ≠ 0) {a : Fin n} (ha : a ∉ I) (k : I) :
    ‖factor X I a k‖ ≤ vol I.card X / prefixVolume X I ∧
    ∀ j l, ‖rem X I a j‖ * ‖pseudo (rows X I) l k‖ ≤ vol I.card X / prefixVolume X I := by
  let f := Function.update (fun i : I => i.val) k a
  have hf : Function.Injective f := by
    intro i j h
    by_cases hi : i = k
    · by_cases hj : j = k
      · exact hi.trans hj.symm
      simp [f,hi,hj] at h
      exact (ha (h.symm ▸ j.property)).elim
    by_cases hj : j = k
    · simp [f,hi,hj] at h
      exact (ha (h ▸ i.property)).elim
    simp [f,hi,hj] at h
    exact h
  let B := X.submatrix f id
  have hb : ∀ j, j ≠ k → ∀ t, B j t = rows X I j t := by
    intro j hj t
    simp [B,rows,f,hj]
  have hm := gram_le X f hf
  rw [Fintype.card_coe] at hm
  have h := comparison (prefix_gram_unit I hX) hb (vol I.card X) (norm_nonneg _) hm
  have he : B k = X a := by funext t;simp [B,f]
  have he' : (B * pseudo (rows X I)) k = factor X I a := by
    funext t
    simp only [factor,Matrix.mul_apply,he]
  have he'' : (B - B * pseudo (rows X I) * rows X I) k = rem X I a := by
    funext t
    simp only [rem,projection,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.sub_apply]
    rw [he]
    simp only [Matrix.mul_apply,he]
  exact ⟨he' ▸ h.1,fun j l => by rw [← he''];exact h.2 j l⟩


theorem factor_bound (hX : X.det ≠ 0) (h : ∀ a ∈ J, a ∉ I) :
    ‖rows X J * (rows X I)ᴴ * (rows X I * (rows X I)ᴴ)⁻¹‖ ≤
    overhead n * vol I.card X / prefixVolume X I := by
  rw [Matrix.mul_assoc,mul_div_assoc]
  apply norm_bound _ (costs J I).2.2
  · exact div_nonneg (norm_nonneg _) (prefix_pos hX I).le
  intro a k
  exact (estimates hX (h a a.property) k).1

theorem product (hX : X.det ≠ 0) (h : ∀ a ∈ J, a ∉ I) :
    ‖rows (rem X I) J‖ * ‖pseudo (rows X I)‖ ≤
    overhead n ^ 2 * (vol I.card X / prefixVolume X I) := by
  let A := rows (rem X I) J
  let B := pseudo (rows X I)
  let R := vol I.card X / prefixVolume X I
  have hr : 0 ≤ R := div_nonneg (norm_nonneg _) (prefix_pos hX I).le
  have hc := overhead_pos n
  have hs (a : J) (k : Fin n) : ‖A a k‖ * ‖B‖ ≤ overhead n * R := by
    rw [← Real.norm_of_nonneg (norm_nonneg (A a k)),← norm_smul]
    apply norm_bound _ (costs I J).2.1 hr
    intro l m
    rw [Matrix.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact (estimates hX (h a a.property) m).2 _ l
  change ‖A‖ * ‖B‖ ≤ overhead n ^ 2 * R
  rw [mul_comm,← Real.norm_of_nonneg (norm_nonneg B),← norm_smul,pow_two,mul_assoc]
  apply norm_bound _ (costs J I).1 (mul_nonneg hc.le hr)
  intro a k
  rw [Matrix.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  exact hs a k

end Replacement
namespace Support

theorem rowReplacement (n : ℕ) :
    ∃ C > (0 : ℝ), ∀ (X : Mat n) (G : Groups n), X.det ≠ 0 → G.valid →
      ∀ i < G.count, ∀ j < i,
        let A := rows X (G.headRows j)
        let B := rows X (G.part i)
        let D := B * Aᴴ * (A * Aᴴ)⁻¹
        D * A = B * priorProjection G X (j+1) ∧
        ‖D‖ ≤ C * vol (G.q j) X / prefixVolume X (G.headRows j) := by
  refine ⟨Replacement.overhead n,Replacement.overhead_pos n,?_⟩
  intro X G hX _ i _ j hj
  constructor
  · unfold priorProjection Groups.headRows
    simp only [Matrix.mul_assoc]
  apply Replacement.factor_bound hX
  intro a ha ht
  exact hj.not_ge ((Groups.mem_part.mp ha) ▸ Groups.mem_head.mp ht)

end Support
end Crossing

