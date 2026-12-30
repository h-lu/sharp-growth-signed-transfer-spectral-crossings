module

public import Proofs.Liouville
public import Crossing.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n : ℕ} {B : Mat n} {v : Fin n → ℂ}

/-- A pointwise enumeration with all algebraic multiplicities retained. -/
def labels (B : Mat n) (v : Fin n → ℂ) : Prop :=
  Finset.univ.val.map v = roots B

theorem tuple_multiset {E : Type*} (f : Fin n → E) :
    Finset.univ.val.map f = (List.ofFn f : Multiset E) := by
  rw [Finset.val_univ_fin, Multiset.map_coe, List.ofFn_eq_map]

theorem enumerate_multiset {E : Type*} (s : Multiset E) (h : s.card = n) :
    ∃ f : Fin n → E, Finset.univ.val.map f = s := by
  subst n
  have hlen : s.toList.length = s.card := Multiset.length_toList _
  refine ⟨fun i => s.toList.get (Fin.cast hlen.symm i), ?_⟩
  rw [tuple_multiset, ← List.ofFn_congr hlen s.toList.get, List.ofFn_get, Multiset.coe_toList]

theorem labels_exists (B : Mat n) : ∃ v, labels B v := enumerate_multiset _ (roots_card B)

theorem labels.perm (h : labels B v) (e : Equiv.Perm (Fin n)) : labels B (v ∘ e) := by
  unfold labels at *
  rw [← h, tuple_multiset, tuple_multiset]
  exact Multiset.coe_eq_coe.mpr (e.ofFn_comp_perm v)

theorem ordered_labels (B : Mat n) :
    ∃ v, labels B v ∧ Antitone (fun i => (v i).re) := by
  obtain ⟨w,hw⟩ := labels_exists B
  let r := fun i => OrderDual.toDual (w i).re
  refine ⟨_, hw.perm (Tuple.sort r), ?_⟩
  intro i j hij
  exact Tuple.monotone_sort r hij

theorem labels.mem (h : labels B v) (i : Fin n) : v i ∈ roots B := by
  rw [← h]
  exact Multiset.mem_map.mpr ⟨i, show i ∈ (Finset.univ : Finset (Fin n)).val by simp, rfl⟩

theorem mem_roots_iff {z : ℂ} : z ∈ roots B ↔ z ∈ spectrum ℂ B := by
  rw [roots, Polynomial.mem_roots B.charpoly_monic.ne_zero,
    Matrix.mem_spectrum_iff_isRoot_charpoly]

theorem norm_root_le {z : ℂ} (hz : z ∈ roots B) : ‖z‖ ≤ ‖B‖ := by
  have h0 : 0 < n := by
    rw [← roots_card B]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨_,hz⟩
  have : NeZero n := ⟨h0.ne'⟩
  exact spectrum.norm_le_norm_of_mem (mem_roots_iff.mp hz)

theorem labels.norm_le (h : labels B v) : ‖v‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_root_le (h.mem i)

theorem labels.parts_eq (h : labels B v) (hv : Antitone (fun i => (v i).re)) :
    parts B = List.ofFn (fun i => (v i).re) := by
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (Multiset.pairwise_sort ..) (List.pairwise_ofFn.mpr (fun _ _ hij => hv hij.le))
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq, ← h, tuple_multiset, Multiset.map_coe, List.map_ofFn]
  rfl

theorem labels.alpha_eq (h : labels B v) (hv : Antitone (fun i => (v i).re)) (i : Fin n) :
    alpha B i = (v i).re := by
  simp [alpha, h.parts_eq hv]

theorem labels_iff_det : labels B v ↔
    ∀ z : ℂ, (z • (1 : Mat n) - B).det = ∏ i, (z - v i) := by
  constructor
  · intro h z
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply, ← Matrix.eval_charpoly,
      (IsAlgClosed.splits _).eval_eq_prod_roots, B.charpoly_monic.leadingCoeff, one_mul,
      ← show _ = B.charpoly.roots from h, Multiset.map_map, Finset.prod_map_val]
    rfl
  · intro h
    let P := ∏ i, (Polynomial.X - Polynomial.C (v i))
    have he : B.charpoly = P := by
      apply Polynomial.funext
      intro z
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, h]
      simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [labels, roots, he, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map v),
      Multiset.map_map, Finset.prod_map_val]
    rfl

end Crossing

