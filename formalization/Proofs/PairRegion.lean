module

public import Proofs.ExactBlocks

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
variable {i j : ℕ} {G : Groups n} {u : Fin n → ℂ} {g : ℝ}
variable {δ M : ℝ} {k l : Fin n}

def simple (Y : Mat n) (δ : ℝ) : Prop :=
  ∀ z ∈ roots Y, (roots Y).count z = 1 ∧
    ∀ w ∈ roots Y, z ≠ w → δ ≤ ‖z-w‖

def shape (G : Groups n) (Y : Mat n) : Prop :=
  ∀ i < G.count, G.size i = 1 ∨
    (G.size i = 2 ∧ alpha Y (G.q i - 1) = alpha Y (G.q i - 2))

def pairRegion (G : Groups n) (M g δ : ℝ) :=
  region G M g ∩ {Y | realMat Y ∧ simple Y δ ∧ shape G Y}

theorem simple.nodup (h : simple Y δ) : (roots Y).Nodup := by
  apply Multiset.nodup_iff_count_le_one.mpr
  intro z
  by_cases hz : z ∈ roots Y
  · exact (h _ hz).1.le
  rw [Multiset.count_eq_zero_of_notMem hz]
  exact Nat.zero_le _

theorem simple.inj (h : simple Y δ) (hu : labels Y u) : Function.Injective u := by
  have hn := h.nodup
  rw [← hu, Multiset.nodup_map_iff_inj_on Finset.univ.nodup] at hn
  intro i j
  exact hn i (by simp) j (by simp)

theorem simple_of_labels (hu : labels Y u) (hd : 0 < δ)
    (h : ∀ i j, i ≠ j → δ ≤ ‖u i-u j‖) : simple Y δ := by
  have hi : Function.Injective u := by
    intro i j he
    by_contra hn
    have := h i j hn
    rw [he,sub_self,norm_zero] at this
    exact hd.not_ge this
  have hn : (roots Y).Nodup := by rw [← hu];exact Finset.univ.nodup.map hi
  intro z hz
  refine ⟨Nat.le_antisymm (Multiset.nodup_iff_count_le_one.mp hn _)
    (Multiset.count_pos.mpr hz),?_⟩
  intro w hw he
  rw [← hu,Multiset.mem_map] at hz hw
  obtain ⟨i,_,rfl⟩ := hz
  obtain ⟨j,_,rfl⟩ := hw
  exact h i j (fun h' => he (congrArg _ h'))

theorem simple_closed (n : ℕ) (hd : 0 < δ) : IsClosed {Y : Mat n | simple Y δ} := by
  apply IsSeqClosed.isClosed
  intro A Y h ht
  choose u hu using fun k => labels_exists (A k)
  obtain ⟨v,hv,φ,_,hφ⟩ := labels.subsequence ht hu
  refine simple_of_labels hv hd fun i j hij => ?_
  have h' := ((tendsto_pi_nhds.mp hφ i).sub (tendsto_pi_nhds.mp hφ j)).norm
  apply ge_of_tendsto' h'
  intro k
  have hk : simple (A (φ k)) δ := h (φ k)
  exact (hk _ ((hu _).mem i)).2 _ ((hu _).mem j) ((hk.inj (hu _)).ne hij)

theorem shape_closed (hG : G.valid) : IsClosed {Y : Mat n | shape G Y} := by
  apply IsSeqClosed.isClosed
  intro A Y h ht i hi
  by_cases h₁ : G.size i = 1
  · exact Or.inl h₁
  have h₂ : ∀ k, G.size i = 2 ∧ alpha (A k) (G.q i - 1) = alpha (A k) (G.q i - 2) :=
    fun k => (h k i hi).resolve_left h₁
  have hq := G.q_le i
  have hn := hG.dim_pos
  exact Or.inr ⟨(h₂ 0).1,tendsto_nhds_unique_of_eventuallyEq
    (((continuous_alpha (show G.q i-1 < n by omega)).tendsto _).comp ht)
    (((continuous_alpha (show G.q i-2 < n by omega)).tendsto _).comp ht)
    (Eventually.of_forall fun k => (h₂ k).2)⟩

theorem compact_pairs (hG : G.valid) (hd : 0 < δ) (M g : ℝ) :
    IsCompact (pairRegion G M g δ) := by
  have hr : IsClosed {Y : Mat n | realMat Y} := by
    simp_rw [← conjugate_fixed]
    exact isClosed_eq (conjugate n).continuous continuous_id
  exact (compact_region hG M g).inter_right (hr.inter ((simple_closed n hd).inter (shape_closed hG)))

theorem conj_root (hr : realMat Y) (hz : z ∈ roots Y) : conj z ∈ roots Y := by
  have hc (z : ℂ) : z ∈ roots Y ↔ (z • (1 : Mat n) - Y).det = 0 := by
    rw [roots,Polynomial.mem_roots Y.charpoly_monic.ne_zero,Polynomial.IsRoot.def,
      Matrix.eval_charpoly,Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]
  rw [hc]
  have he : conj z • (1 : Mat n) - Y =
      (starRingEnd ℂ).mapMatrix (z • (1 : Mat n) - Y) := by
    rw [map_sub,show (starRingEnd ℂ).mapMatrix Y = Y from (conjugate_fixed _).mpr hr]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [he,← RingHom.map_det,(hc z).mp hz,map_zero]

end Spectral
end Crossing

