module

public import Proofs.ProjectRows
public import Proofs.Border
public import Proofs.MaxRows

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {I J S : Rows n} {X Y Z : Mat n} {a b x ε K : ℝ}

namespace Groups

@[simp] theorem mem_part {t : Fin n} : t ∈ G.part i ↔ G.group t = i := by simp [part]
@[simp] theorem mem_before {t : Fin n} : t ∈ G.before i ↔ G.group t < i := by simp [before]
@[simp] theorem mem_head {t : Fin n} : t ∈ G.headRows i ↔ G.group t ≤ i := by
  simp [headRows]
@[simp] theorem mem_tail {t : Fin n} : t ∈ G.tailRows i ↔ i < G.group t := by simp [tailRows]

theorem group_part (t : G.part i) : G.group t.val = i := mem_part.mp t.property

theorem before_succ (G : Groups n) (i : ℕ) :
    G.before (i+1) = G.before i ∪ G.part i := by
  ext k
  simp [le_iff_lt_or_eq]

theorem q_eq (G : Groups n) (i : ℕ) : G.q i = (G.before i).card + G.size i := by
  rw [q,headRows,before_succ,Finset.card_union_of_disjoint]
  · rfl
  rw [Finset.disjoint_left]
  exact fun _ h h' => (mem_before.mp h).ne (mem_part.mp h')

theorem head_mono (G : Groups n) : Monotone G.headRows := by
  intro i j hij t ht
  exact mem_head.mpr ((mem_head.mp ht).trans hij)

theorem q_mono (G : Groups n) : Monotone G.q :=
  fun _ _ h => Finset.card_le_card (G.head_mono h)

theorem q_le (G : Groups n) (i : ℕ) : G.q i ≤ n := by
  simpa [q] using Finset.card_le_univ (G.headRows i)

theorem size_le (G : Groups n) (i : ℕ) : G.size i ≤ n := by
  simpa [size] using Finset.card_le_univ (G.part i)

theorem size_largest (hi : i < G.count) : G.size i ≤ G.largest :=
  Finset.le_sup (f := G.size) (Finset.mem_range.mpr hi)

theorem largest_le (G : Groups n) : G.largest ≤ n := Finset.sup_le fun i _ => G.size_le i

namespace valid
variable (h : G.valid)
include h

theorem mono : Monotone G.group := h.2.1
theorem group_lt (i : Fin n) : G.group i < G.count := h.2.2.1 i
theorem card_pos : 0 < G.count := h.1
theorem last_lt : G.last < G.count := Nat.sub_lt h.1 Nat.one_pos
theorem nonempty (hi : i < G.count) : Nonempty (G.part i) := by
  obtain ⟨t,ht⟩ := h.2.2.2 i hi
  exact ⟨t,mem_part.mpr ht⟩
theorem size_pos (hi : i < G.count) : 0 < G.size i :=
  Finset.card_pos.mpr (Finset.nonempty_coe_sort.mp (h.nonempty hi))
theorem q_pos (hi : i < G.count) : 0 < G.q i := by
  rw [q_eq];exact Nat.add_pos_right _ (h.size_pos hi)
theorem dim_pos : 0 < n := (h.size_pos h.1).trans_le (G.size_le 0)

theorem all : G.headRows G.last = Finset.univ := by
  ext t
  simp [show G.group t ≤ G.last from Nat.le_sub_one_of_lt (h.group_lt t)]

theorem q_last : G.q G.last = n := by simp [q,h.all]

theorem q_lt (hi : i < G.last) : G.q i < n := by
  have hz := h.size_pos (show i+1 < G.count from (Nat.succ_le_of_lt hi).trans_lt h.last_lt)
  have hh := G.q_le (i+1)
  rw [q_eq] at hh
  change (G.before (i+1)).card < n
  omega

omit h in
theorem between (G : Groups n) (hj : j < i) : G.q j ≤ (G.before i).card := by
  exact Finset.card_le_card fun _ ht => mem_before.mpr (lt_of_le_of_lt (mem_head.mp ht) hj)

theorem before_eq (i : ℕ) (t : Fin n) : G.group t < i ↔ t.val < (G.before i).card := by
  constructor
  · intro ht
    have hh : Finset.Iic t ⊆ G.before i := fun x hx =>
      mem_before.mpr ((h.mono (Finset.mem_Iic.mp hx)).trans_lt ht)
    have hh' := Finset.card_le_card hh
    rwa [Fin.card_Iic] at hh'
  · intro ht
    by_contra! h'
    have hh : G.before i ⊆ Finset.Iio t := by
      intro x hx
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun he =>
        (mem_before.mp hx).not_ge (h'.trans (h.mono he)))
    have hh' := Finset.card_le_card hh
    rw [Fin.card_Iio] at hh'
    exact ht.not_ge hh'

theorem head_eq (i : ℕ) (t : Fin n) : G.group t ≤ i ↔ t.val < G.q i :=
  (Nat.lt_succ_iff.symm).trans (h.before_eq (i+1) t)

theorem part_eq (i : ℕ) (t : Fin n) :
    G.group t = i ↔ (G.before i).card ≤ t.val ∧ t.val < G.q i := by
  rw [← h.head_eq,← not_lt,← h.before_eq]
  omega

theorem count_le : G.count ≤ n := by
  let f := fun t : Fin n => (⟨G.group t,h.group_lt t⟩ : Fin G.count)
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨t,ht⟩ := h.2.2.2 j.val j.isLt
    exact ⟨t,Fin.ext ht⟩
  simpa using Fintype.card_le_of_surjective f hs

end valid
end Groups
end Crossing
