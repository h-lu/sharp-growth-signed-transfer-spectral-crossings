module

public import Proofs.BlockPack
public import Proofs.LoopRoots
public import Proofs.Backward
public import Crossing.Recovery

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {I J S : Rows n} {X Y Z : Mat n} {a b x ε K : ℝ}

open Matrix
variable {ρ δ : ℝ} {w : Fin n → ℂ}

theorem alpha_anti (X : Mat n) : AntitoneOn (alpha X) (Iio n) := by
  obtain ⟨v,hv,h⟩ := ordered_labels X
  intro i hi j hj hij
  rw [show alpha X i = _ from hv.alpha_eq h ⟨i,hi⟩,
    show alpha X j = _ from hv.alpha_eq h ⟨j,hj⟩]
  exact h (show (⟨i,hi⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)

theorem labels.dual (h : labels X w) : labels (-star X) (fun i => -conj (w i)) := by
  rw [labels_iff_det]
  intro z
  have he : z • (1 : Mat n) - -star X = -((-conj z) • (1 : Mat n) - X)ᴴ := by
    simp [Matrix.star_eq_conjTranspose,neg_sub,sub_neg_eq_add,add_comm]
  rw [he,det_neg,det_conjTranspose,(labels_iff_det.mp h),Complex.star_def,map_prod]
  rw [← Finset.card_univ,← Finset.prod_neg]
  apply Finset.prod_congr rfl
  intro i _
  simp [sub_eq_add_neg,add_comm]

theorem roots_dual (X : Mat n) : roots (-star X) = (roots X).map (fun z => -conj z) := by
  obtain ⟨w,hw⟩ := labels_exists X
  rw [← hw.dual,← hw,Multiset.map_map]
  rfl

theorem alpha_dual [NeZero n] (X : Mat n) : alpha (-star X) 0 = -alpha X (n-1) := by
  obtain ⟨w,hw,ho⟩ := ordered_labels X
  let k : Fin n := ⟨n-1,by have := NeZero.ne n;omega⟩
  have hk : alpha X (n-1) = (w k).re := hw.alpha_eq ho k
  rw [hk]
  refine top_eq ⟨_,hw.dual.mem k,by simp⟩ ?_
  intro z hz
  rw [← hw.dual,Multiset.mem_map] at hz
  obtain ⟨i,_,rfl⟩ := hz
  simp only [Complex.neg_re,Complex.conj_re,neg_le_neg_iff]
  exact ho (show i ≤ k from show i.val ≤ n-1 from Nat.le_sub_one_of_lt i.isLt)

theorem diskCap.dual (h : diskCap m ρ X) : diskCap m ρ (-star X) := by
  intro z
  rw [roots_dual,Multiset.filter_map,Multiset.card_map]
  refine le_trans (le_of_eq (congrArg Multiset.card (Multiset.filter_congr ?_))) (h (-conj z))
  intro u _
  change ‖-conj u-z‖ ≤ _ ↔ _
  have he : -conj u-z = -conj (u - -conj z) := by simp;ring
  rw [he,norm_neg,Complex.norm_conj]

theorem diskCap.of_le {Y : Mat m} {k : ℕ} (h : diskCap k ρ X)
    (hle : roots Y ≤ roots X) : diskCap k ρ Y := fun z =>
  (Multiset.card_le_card (Multiset.filter_le_filter _ hle)).trans (h z)

theorem diskCap.full (X : Mat n) (ρ : ℝ) : diskCap n ρ X := fun _ =>
  (Multiset.card_le_card (Multiset.filter_le _ _)).trans (roots_card X).le

theorem diskCap.simple (hd : 0 < δ)
    (h : ∀ z ∈ roots X, (roots X).count z = 1 ∧ ∀ w ∈ roots X, z ≠ w → δ ≤ ‖z-w‖) :
    diskCap 1 (δ/3) X := by
  obtain ⟨u,hu⟩ := labels_exists X
  intro z
  let F := Finset.univ.filter fun i => ‖u i-z‖ ≤ δ/3
  rw [← hu,Multiset.filter_map,Multiset.card_map,← Finset.filter_val]
  change F.card ≤ _
  rcases F.eq_empty_or_nonempty with hF|⟨i,hi⟩
  · simp [hF]
  have hc := (h _ (hu.mem i)).1.le
  rw [← hu,Multiset.count_map,← Finset.filter_val] at hc
  apply le_trans (Finset.card_le_card _) (show
    (Finset.univ.filter fun j => u i = u j).card ≤ _ from hc)
  intro j hj
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  by_contra hh
  have h' := (h _ (hu.mem i)).2 _ (hu.mem j) hh
  have ht := norm_sub_le_norm_sub_add_norm_sub (u i) z (u j)
  rw [norm_sub_rev z] at ht
  linarith [(Finset.mem_filter.mp hi).2,(Finset.mem_filter.mp hj).2]

theorem roots_conjugated {A P : Path n} (hd : (P x).det ≠ 0) :
    roots (conjugated A P x) = roots (A x) := by
  rw [roots,conjugated,charpoly_mul_comm,← mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),one_mul,roots]

theorem spectralFrame.cap {A P : Path n} (h : spectralFrame G A P a b K) (hg : G.valid)
    (hi : i < G.count) (hx : x ∈ Icc a b) (hc : diskCap m ρ (A x)) :
    diskCap m ρ (takeMat (G.part i) (conjugated A P x)) := by
  apply hc.of_le
  rw [← roots_conjugated (P := P) (h.2 x hx).1]
  exact Groups.roots_le hg (h.2 x hx).2.2.2.2.1 hi

theorem spectralFrame.alpha {A P : Path n} (h : spectralFrame G A P a b K)
    (hi : i < G.count) (hx : x ∈ Icc a b) (hj : j < G.size i) :
    alpha (takeMat (G.part i) (conjugated A P x)) j = alpha (A x) ((G.before i).card+j) := by
  have he := (h.2 x hx).2.2.2.2.2 i hi
  unfold Crossing.alpha
  have hp : parts (takeMat (G.part i) (conjugated A P x)) =
      ((parts (A x)).drop (G.before i).card).take (G.size i) := by
    rw [parts,roots,charpoly_takeMat]
    exact he
  rw [hp,List.getElem?_take,ite_eq_left hj,List.getElem?_drop]

end Crossing
