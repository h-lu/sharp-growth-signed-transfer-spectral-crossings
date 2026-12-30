module

public import Proofs.MinorMargin

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

def reverseMat (n : ℕ) : Mat n := selectMat Fin.rev

theorem reverse_left (X : Mat n) : reverseMat n * X = X.submatrix Fin.rev id :=
  select_mul _ _

theorem reverse_star (n : ℕ) : (reverseMat n)ᴴ = reverseMat n := by
  rw [reverseMat,selectMat,conjTranspose_submatrix,conjTranspose_one]
  ext i j
  simp only [submatrix_apply,Equiv.refl_apply,Matrix.one_apply]
  have h : i = j.rev ↔ i.rev = j := by
    constructor <;> rintro rfl <;> simp
  by_cases he : i.rev = j <;> simp [h,he]

theorem reverse_right (X : Mat n) : X * reverseMat n = X.submatrix id Fin.rev := by
  rw [← reverse_star n]
  exact mul_select _ _

@[simp] theorem reverse_cancel (n : ℕ) : reverseMat n * reverseMat n = 1 := by
  rw [reverse_left]
  ext i j
  change (1 : Mat n) i.rev.rev j = _
  rw [Fin.rev_rev]

theorem reverse_inv (n : ℕ) : (reverseMat n)⁻¹ = reverseMat n :=
  Matrix.inv_eq_right_inv (reverse_cancel n)

theorem reverse_real (n : ℕ) : realMat (reverseMat n) :=
  fun i j => real_one n i.rev j

theorem reverse_bound (n : ℕ) [NeZero n] : invBound (reverseMat n) 1 := by
  have hn : ‖reverseMat n‖ = 1 := select_norm (Fin.revPerm (n := n)).injective
  exact ⟨det_ne_zero_of_right_inverse (reverse_cancel _),hn.le,by rw [reverse_inv,hn]⟩

theorem reverse_act (v : Vec n) (i : Fin n) : act (reverseMat n) v i = v i.rev := by
  change ((1 : Mat n) *ᵥ v.ofLp) i.rev = _
  rw [one_mulVec]

theorem reverse_norm (v : Vec n) : ‖act (reverseMat n) v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg sqrt (Fintype.sum_equiv Fin.revPerm _ _ (fun i => by rw [reverse_act];rfl))

def reversedIndex (I : Index n j) : Index n j :=
  OrderEmbedding.ofStrictMono (fun i => (I i.rev).rev) (fun _ _ h =>
    Fin.rev_lt_rev.mpr (I.strictMono (Fin.rev_lt_rev.mpr h)))

theorem reverse_wedge (I J : Index n j) (X : Mat n) :
    ‖wedge j (X * reverseMat n) I J‖ = ‖wedge j X I (reversedIndex J)‖ := by
  have he : (X * reverseMat n).submatrix I J =
      (X.submatrix I (reversedIndex J)).submatrix id Fin.revPerm := by
    rw [reverse_right]
    ext i k
    change X (I i) (J k).rev = X (I i) (J k.rev.rev).rev
    rw [Fin.rev_rev]
  rw [wedge,wedge,of_apply,of_apply,he,det_permute',norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := j))) with hs|hs <;> simp [hs]

theorem positiveMinors.large (h : positiveMinors Z δ) : Margins.large Z δ :=
  fun j hj I J => (h.2 j hj I J).trans (Complex.re_le_norm _)

theorem positiveMinors.rev (h : positiveMinors Z δ) : Margins.large (Z*reverseMat n) δ := by
  intro j hj I J
  rw [reverse_wedge]
  exact h.large j hj _ _

namespace Groups
def flip (G : Groups n) : Groups n := ⟨G.count,fun i => G.last - G.group i.rev⟩

theorem valid.flip (hg : G.valid) : G.flip.valid := by
  refine ⟨hg.1,fun i j h => Nat.sub_le_sub_left (hg.mono (Fin.rev_le_rev.mpr h)) _,
    fun i => (Nat.sub_le ..).trans_lt hg.last_lt,?_⟩
  intro j hj
  change j < G.count at hj
  obtain ⟨t,ht⟩ := hg.2.2.2 (G.last-j) ((Nat.sub_le ..).trans_lt hg.last_lt)
  refine ⟨t.rev,?_⟩
  simp only [Groups.flip,Fin.rev_rev,ht,last]
  omega

theorem valid.flip_eq (hg : G.valid) (t : Fin n) :
    G.last - G.flip.group t = G.group t.rev :=
  Nat.sub_sub_self (Nat.le_sub_one_of_lt (hg.group_lt _))

theorem valid.mem_flip (hg : G.valid) (t : Fin n) :
    t ∈ G.flip.part 0 ↔ t.rev ∈ G.part G.last := by
  rw [mem_part,mem_part]
  constructor
  · intro h;rw [← hg.flip_eq t,h,Nat.sub_zero]
  intro h
  change G.last - G.group t.rev = 0
  rw [h,Nat.sub_self]

theorem valid.flip_size (hg : G.valid) : G.flip.size 0 = G.size G.last := by
  apply Finset.card_bij (fun t _ => t.rev)
  · exact fun t ht => (hg.mem_flip _).mp ht
  · exact fun _ _ _ _ h => Fin.revPerm.injective h
  exact fun t ht => ⟨t.rev,(hg.mem_flip _).mpr (by rwa [Fin.rev_rev]),Fin.rev_rev _⟩

theorem flip_diag (hX : G.diag X = X) :
    G.flip.diag (reverseMat n * X * reverseMat n) = reverseMat n * X * reverseMat n := by
  rw [reverse_left,reverse_right]
  apply diag_iff.mpr
  intro i j hij
  exact diag_iff.mp hX _ _ (fun e => hij (congrArg (G.last - ·) e))

end Groups
end Crossing
