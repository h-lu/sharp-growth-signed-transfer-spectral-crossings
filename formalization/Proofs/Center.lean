module

public import Proofs.Jets

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing
namespace Cluster
open Adapt Metric
variable {n m k : ℕ} {B X Y : Mat n} {S : Finset (Fin n)} {u : Fin n → ℂ} {z : ℂ}
  {M ρ L K δ η d : ℝ}

section Bounds
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lipschitz (M : ℝ) {f : E → F} (hf : ContDiff ℝ 1 f) :
    ∃ L > (0:ℝ), ∀ x y : E, ‖x‖ ≤ M → ‖y‖ ≤ M → ‖f x - f y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨C,h⟩ := hf.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:E) M) (isCompact_closedBall _ _)
  refine ⟨C+1,by positivity,fun x y hx hy => ?_⟩
  have ht := h.dist_le_mul x (by simpa [mem_closedBall] using hx)
    y (by simpa [mem_closedBall] using hy)
  rw [dist_eq_norm,dist_eq_norm] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem finite_upper {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ∈ s, f i ≤ C := by
  obtain ⟨C,hC⟩ := (s.finite_toSet.image f).bddAbove
  exact ⟨max 1 C,le_max_left _ _,fun i hi => (hC ⟨i,hi,rfl⟩).trans (le_max_right _ _)⟩
end Bounds

theorem jet_control (n k : ℕ) (M : ℝ) :
    ∃ L > (0:ℝ), ∀ {B : Mat n} {u : Fin n → ℂ} {z : ℂ} {S : Finset (Fin n)} {δ : ℝ},
      labels B u → ‖B‖ ≤ M → ‖z‖ ≤ M → k < S.card → 0 ≤ δ →
      (∀ i ∈ S, ‖z-u i‖ ≤ δ) → ‖jet detAt k (B,z)‖ ≤ L*δ := by
  obtain ⟨L,hL,h⟩ := lipschitz M
    (((jet_smooth (factors_smooth n) k).of_le (le_top : (1:WithTop ℕ∞) ≤ ⊤)).restrict_scalars ℝ)
  refine ⟨L,hL,?_⟩
  intro B u z S δ hB hb hz hk hd hs
  let v := fun i => if i ∈ S then z else u i
  have hu := hB.norm_le.trans hb
  have hv : ‖v‖ ≤ M := by
    apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hb)).mpr
    intro i
    unfold v
    split
    · exact hz
    · exact (norm_le_pi_norm u i).trans hu
  have hh : ‖u-v‖ ≤ δ := by
    apply (pi_norm_le_iff_of_nonneg hd).mpr
    intro i
    rw [Pi.sub_apply,norm_sub_rev]
    unfold v
    split
    next hi => exact hs i hi
    next => simpa using hd
  have ht := h (u,z) (v,z) (max_le hu hz) (max_le hv hz)
  rw [jet_vanish (u := v) (fun i hi => by simp [v,hi]) hk,sub_zero] at ht
  rw [jet_eq hB]
  apply ht.trans
  apply mul_le_mul_of_nonneg_left _ hL.le
  rw [Prod.norm_def]
  exact max_le hh (by simp [hd])

abbrev Point (n : ℕ) := (Mat n × ℂ) × (Fin n → ℂ)

def domain (S : Finset (Fin n)) (M ρ : ℝ) : Set (Point n) :=
  {q | ‖q‖ ≤ M ∧ labels q.1.1 q.2 ∧ ∀ i ∈ Sᶜ, ρ ≤ ‖q.1.2 - q.2 i‖}

theorem domain_compact (S : Finset (Fin n)) (M ρ : ℝ) : IsCompact (domain S M ρ) := by
  apply (isCompact_closedBall (0:Point n) M).of_isClosed_subset
  · rw [← isSeqClosed_iff_isClosed]
    intro p q hp h
    exact ⟨le_of_tendsto' h.norm (fun i => (hp i).1),
      labels.limit h.fst_nhds.fst_nhds h.snd_nhds (fun i => (hp i).2.1),
      fun i hi => ge_of_tendsto' (h.fst_nhds.snd_nhds.sub
        (((continuous_apply i).tendsto _).comp h.snd_nhds)).norm (fun j => (hp j).2.2 i hi)⟩
  · intro p hp
    simpa only [mem_closedBall,dist_zero_right] using hp.1


def nearby (S : Finset (Fin n)) (q : Point n) (c : Mat n → ℂ) (L : ℝ) : Prop :=
  ∀ δ ≥ (0:ℝ), (∀ i ∈ S, ‖q.1.2 - q.2 i‖ ≤ δ) → ‖q.1.2 - c q.1.1‖ ≤ L*δ

theorem local_center (hm : 1 ≤ S.card) (hr : 0 < ρ)
    {q : Point n} (hq : q ∈ domain S M ρ) :
    ∃ (c : Mat n → ℂ) (L : ℝ), ContDiff ℝ 2 c ∧ 0 < L ∧
      ∀ᶠ p in 𝓝[domain S M ρ] q, nearby S p c L := by
  by_cases hu : ∀ i ∈ S, q.2 i = q.1.2
  · have hv : ∀ i ∈ Sᶜ, q.2 i ≠ q.1.2 := by
      intro i hi he
      have h := hq.2.2 i hi
      rw [he,sub_self,norm_zero] at h
      exact hr.not_ge h
    obtain ⟨c,L,hc,hL,h⟩ := center_at hq.2.1 hu hv hm
    obtain ⟨K,hK,h'⟩ := jet_control n (S.card-1) M
    refine ⟨c,L*K,hc,mul_pos hL hK,?_⟩
    have hp : Tendsto (Prod.fst : Point n → Mat n × ℂ) (𝓝[domain S M ρ] q) (𝓝 q.1) :=
      (continuous_fst.tendsto q).mono_left nhdsWithin_le_nhds
    filter_upwards [hp.eventually h,self_mem_nhdsWithin] with p he hd
    intro δ hδ hs
    have hb := le_trans (norm_fst_le p) hd.1
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left
      (h' hd.2.1 ((norm_fst_le _).trans hb) ((norm_snd_le _).trans hb)
        (by omega : S.card-1 < S.card) hδ hs) hL.le)
  push Not at hu
  obtain ⟨i,hi,hi'⟩ := hu
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hi'.symm)
  let L := (‖q.1.2‖+1)/‖q.1.2 - q.2 i‖
  have hL : 0 < L := by unfold L; positivity
  have hc : Continuous (fun p : Point n => L*‖p.1.2 - p.2 i‖) := by fun_prop
  have ht : ∀ᶠ p in 𝓝 q, ‖p.1.2‖ < L * ‖p.1.2-p.2 i‖ :=
    (show Continuous (fun p : Point n => ‖p.1.2‖) by fun_prop).continuousAt.eventually_lt
      hc.continuousAt (by unfold L; rw [div_mul_cancel₀ _ hp.ne']; linarith)
  refine ⟨fun _ => 0,L,contDiff_const,hL,?_⟩
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with p hh
  intro δ _ hs
  rw [sub_zero]
  exact hh.le.trans (mul_le_mul_of_nonneg_left (hs _ hi) hL.le)

theorem finite_center (S : Finset (Fin n)) (M : ℝ) (hr : 0 < ρ) :
    ∃ (T : Finset (Mat n → ℂ)) (L : ℝ), 1 ≤ L ∧ (∀ c ∈ T, ContDiff ℝ 2 c) ∧
      ∀ q ∈ domain S M ρ, 1 ≤ S.card → ∃ c ∈ T, nearby S q c L := by
  classical
  by_cases hm : 1 ≤ S.card
  swap
  · exact ⟨∅,1,le_rfl,by simp,fun _ _ h => (hm h).elim⟩
  choose c L hc hL h using (fun q (hq : q ∈ domain S M ρ) => local_center hm hr hq)
  let U := fun q (hq : q ∈ domain S M ρ) => {p | nearby S p (c q hq) (L q hq)}
  obtain ⟨t,ht⟩ := (domain_compact S M ρ).elim_nhdsWithin_subcover' U h
  obtain ⟨C,hC,hC'⟩ := finite_upper t (fun p : domain S M ρ => L p p.property)
  refine ⟨t.image (fun p : domain S M ρ => c p p.property),C,hC,?_,?_⟩
  · intro f hf
    obtain ⟨p,-,rfl⟩ := Finset.mem_image.mp hf
    exact hc _ _
  intro q hq _
  obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hq)
  obtain ⟨hp',he⟩ := mem_iUnion.mp hp
  exact ⟨_,Finset.mem_image_of_mem _ hp',fun δ hd hs => (he δ hd hs).trans
    (mul_le_mul_of_nonneg_right (hC' p hp') hd)⟩

theorem centers (n : ℕ) (M : ℝ) (hr : 0 < ρ) :
    ∃ (T : Finset (Mat n → ℂ)) (L : ℝ), 1 ≤ L ∧ (∀ c ∈ T, ContDiff ℝ 2 c) ∧
    ∀ {B : Mat n} {u : Fin n → ℂ} {z : ℂ} {S : Finset (Fin n)} {δ : ℝ},
      labels B u → ‖B‖ ≤ M → ‖z‖ ≤ M → 1 ≤ S.card → 0 ≤ δ →
      (∀ i ∈ S, ‖z-u i‖ ≤ δ) → (∀ i ∈ Sᶜ, ρ ≤ ‖z-u i‖) →
      ∃ c ∈ T, ‖z-c B‖ ≤ L*δ := by
  classical
  choose T L hL hc h using (fun S : Finset (Fin n) => finite_center S M hr)
  obtain ⟨K,hK,hK'⟩ := finite_upper Finset.univ L
  refine ⟨Finset.univ.biUnion T,K,hK,?_,?_⟩
  · intro f hf
    obtain ⟨S,-,he⟩ := Finset.mem_biUnion.mp hf
    exact hc S f he
  intro B u z S δ hB hb hz hm hd hs hs'
  have hq : ((B,z),u) ∈ domain S M ρ := ⟨max_le (max_le hb hz) (hB.norm_le.trans hb),hB,hs'⟩
  obtain ⟨c,hc',hh⟩ := h S _ hq hm
  exact ⟨c,Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,hc'⟩,(hh δ hd hs).trans
    (mul_le_mul_of_nonneg_right (hK' _ (Finset.mem_univ _)) hd)⟩

end Cluster
end Crossing
