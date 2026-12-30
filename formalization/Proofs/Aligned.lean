module

public import Proofs.CutBands

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
variable {i j : ℕ} {G : Groups n} {u : Fin n → ℂ} {g : ℝ}

open Matrix

def mask (G : Groups n) (i : ℕ) : Mat n :=
  diagonal fun k => if G.group k = i then 1 else 0

def aligned (G : Groups n) (Y P : Mat n) : Prop :=
  ∀ i < G.count, bands G Y i * P = P * mask G i

theorem aligned_iff : aligned G Y P ↔ ∀ i < G.count, ∀ k : Fin n,
    act (bands G Y i) (colVec P k) = if G.group k = i then colVec P k else 0 := by
  constructor
  · intro h i hi k
    rw [← col_mul,h i hi]
    ext l
    change (P * mask G i) l k = _
    rw [mask,mul_diagonal]
    split <;> simp [colVec]
  intro h i hi
  ext l k
  have he := congrArg (fun v : Vec n => v l) (h i hi k)
  rw [← col_mul] at he
  rw [mask,mul_diagonal]
  split <;> rename_i hh <;> simp [hh,colVec] at he ⊢ <;> exact he

theorem initial_aligned (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g)
    (hu : labels Y u) (ho : Antitone fun k => (u k).re) : aligned G Y (initial hu) := by
  classical
  rw [aligned_iff]
  intro i _ k
  rw [bands,project _ (hu.mem k) (initial_mem hu k)]
  simp only [band_iff hG hg hs i k (hu.alpha_eq ho k)]

theorem aligned.diag (hG : G.valid) (ha : aligned G Y P) (hd : P.det ≠ 0) :
    G.diag (P⁻¹ * Y * P) = P⁻¹ * Y * P := by
  apply Groups.diag_iff.mpr
  intro k l h
  let i := G.group k
  have e := ha i (hG.group_lt k)
  have hi : mask G i * P⁻¹ = P⁻¹ * bands G Y i := by
    have hp := isUnit_iff_ne_zero.mpr hd
    rw [← Matrix.nonsing_inv_mul_cancel_left P (mask G i) hp,← e,mul_assoc P⁻¹,
      mul_assoc, Matrix.mul_nonsing_inv _ hp, mul_one]
  have he : mask G i * (P⁻¹ * Y * P) = (P⁻¹ * Y * P) * mask G i := by
    rw [← mul_assoc,← mul_assoc,hi,mul_assoc P⁻¹,show bands G Y i * Y = Y * bands G Y i from comm Y _,
      ← mul_assoc,mul_assoc (P⁻¹ * Y),e,mul_assoc (P⁻¹ * Y)]
  have hh := congrArg (fun A : Mat n => A k l) he
  simpa [mask,diagonal_mul,mul_diagonal,i,Ne.symm h] using hh

theorem block_eigen (hz : z ∈ (block G Z i).charpoly.roots) (hd : G.diag Z = Z) :
    ∃ v : Vec n, v ≠ 0 ∧ act Z v = z • v ∧ act (mask G i) v = v := by
  let B := block G Z i
  have h : (z • (1 : Matrix (G.part i) (G.part i) ℂ) - B).det = 0 := by
    rw [Matrix.smul_one_eq_diagonal,← Matrix.scalar_apply,← Matrix.eval_charpoly]
    exact (Polynomial.mem_roots B.charpoly_monic.ne_zero).mp hz
  obtain ⟨w,hw,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he
  let v := fun t : Fin n => if ht : t ∈ G.part i then w ⟨t,ht⟩ else 0
  have hv : ∀ t : G.part i, v t.val = w t := fun t => dite_eq_left t.property
  refine ⟨WithLp.toLp 2 v, ?_, ?_, ?_⟩
  · intro h'
    apply hw
    funext t
    rw [← hv t]
    exact congrArg (fun a : Vec n => a t.val) h'
  · ext t
    change ∑ k, Z t k * v k = z * v t
    rw [← Finset.sum_subset (Finset.subset_univ (G.part i)) (fun k _ hk =>
      show Z t k * v k = 0 by simp only [v,dite_eq_right hk,mul_zero])]
    by_cases ht : t ∈ G.part i
    · rw [← Finset.sum_coe_sort,show v t = _ from hv ⟨t,ht⟩]
      simp only [hv]
      exact congrFun he.symm ⟨t,ht⟩
    rw [show v t = 0 from dite_eq_right ht,mul_zero]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Groups.diag_iff.mp hd t k (fun e =>
      ht (Groups.mem_part.mpr (e.trans (Groups.mem_part.mp hk)))),zero_mul]
  · ext t
    change (mask G i *ᵥ v) t = v t
    rw [mask,mulVec_diagonal]
    split
    · rw [one_mul]
    next ht => rw [zero_mul, show v t = 0 from dite_eq_right (mt Groups.mem_part.mp ht)]


theorem act_nonzero (hd : P.det ≠ 0) (hv : v ≠ 0) : act P v ≠ 0 := by
  intro h
  apply hv
  have hi := congrArg (act P⁻¹) h
  rwa [← act_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),act_one,act_zero] at hi

theorem aligned.roots_eq (hG : G.valid) (ha : aligned G Y P) (hd : P.det ≠ 0)
    (hg : 0 < g) (hs : gapBound G Y g) (hi : i < G.count) :
    (block G (P⁻¹ * Y * P) i).charpoly.roots = inRegion Y (band G Y i) := by
  classical
  have hz := ha.diag hG hd
  have he : roots (P⁻¹ * Y * P) = roots Y := by
    rw [roots,charpoly_mul_comm,← mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      one_mul,roots]
  have hle := Groups.roots_le hG hz hi
  rw [he,roots,charpoly_takeMat] at hle
  apply Multiset.eq_of_le_of_card_le
  · apply Multiset.le_filter.mpr
    refine ⟨hle,?_⟩
    intro z hm
    obtain ⟨v,hv,hev,hu⟩ := block_eigen hm hz
    have hv' : act Y (act P v) = z • act P v := by
      have hh := congrArg (act P) hev
      rwa [← act_mul,← mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _
        (isUnit_iff_ne_zero.mpr hd), act_mul,← op_act P (z • v), map_smul, op_act] at hh
    have hproj : act (bands G Y i) (act P v) = act P v := by
      rw [← act_mul,ha i hi, act_mul,hu]
    by_contra h
    rw [bands,project _ (Multiset.mem_of_le hle hm) (eigen_mem hv'),
      ite_eq_right h] at hproj
    exact act_nonzero hd hv hproj.symm
  rw [band_card hG hg hs, ← show (takeMat (G.part i) (P⁻¹ * Y * P)).charpoly =
      (block G (P⁻¹ * Y * P) i).charpoly from charpoly_takeMat _ _]
  exact (roots_card _).symm.le

theorem aligned.ordered (hG : G.valid) (ha : aligned G Y P) (hd : P.det ≠ 0)
    (hg : 0 < g) (hs : gapBound G Y g) (hi : i < G.count) :
    (((block G (P⁻¹ * Y * P) i).charpoly.roots).map Complex.re).sort (· ≥ ·) =
    ((parts Y).drop (G.before i).card).take (G.size i) := by
  rw [ha.roots_eq hG hd hg hs hi, band_part hG hg hs]

end Spectral
end Crossing

