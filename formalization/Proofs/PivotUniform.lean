module

public import Proofs.Pivot

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {τ B σ C₀ C₁ D R s r κ : ℝ} {I J : Rows n}
  {out inn S₀ : Side n} {Z X Y : Mat n} {v u z : Vec n}
open Real Matrix

theorem continuous_act_mat {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (v : Vect κ) : Continuous (fun X : Matrix ι κ ℂ => act X v) :=
  (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp (continuous_id.matrix_mulVec
    (continuous_const (y := v.ofLp)))

theorem continuous_minor (I J : Index n j) :
    Continuous (fun Z : Mat n => wedge j Z I J) :=
  (continuous_id.matrix_submatrix I J).matrix_det

theorem closed_rank (I J : Rows n) (δ : ℝ) :
    IsClosed {Z : Mat n | maximalRank Z I J δ} := by
  have hc : Continuous (fun Z : Mat n => rect Z I J) :=
    continuous_id.matrix_submatrix Subtype.val Subtype.val
  unfold maximalRank
  dsimp only
  by_cases h : I.card ≤ J.card
  · simp only [ite_eq_left h,Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const
      ((continuous_act_mat v).comp hc.matrix_conjTranspose).norm
  simp only [ite_eq_right h,Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_le continuous_const ((continuous_act_mat v).comp hc).norm

theorem uniform_positive_choice {α ι : Type} [TopologicalSpace α] {S : Set α}
    (hc : IsCompact S) (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i))
    (h : ∀ Z ∈ S, ∃ i, 0 < f i Z) :
    ∀ᶠ d in 𝓝 (0:ℝ), ∀ Z ∈ S, ∃ i, d ≤ f i Z := by
  apply hc.induction_on (p := fun T => ∀ᶠ d in 𝓝 (0:ℝ), ∀ Z ∈ T, ∃ i, d ≤ f i Z)
  · simp
  · exact fun _ _ hst ht => ht.mono fun _ hd Z hz => hd Z (hst hz)
  · intro _ _ hs ht
    filter_upwards [hs,ht] with d hd hd' Z hz
    exact hz.elim (hd Z) (hd' Z)
  intro Z hz
  obtain ⟨i,hi⟩ := h _ hz
  obtain ⟨r,hr,hr'⟩ := exists_between hi
  refine ⟨{X | r < f i X},mem_nhdsWithin_of_mem_nhds
    ((hf i).continuousAt.eventually (lt_mem_nhds hr')),?_⟩
  filter_upwards [gt_mem_nhds hr] with d hd X hx
  exact ⟨i,(lt_trans hd hx).le⟩

namespace Pivot
variable {U W : Rows n}

def ordered (I J U W : Rows n) (j : ℕ) (p : Index n j × Index n j) :=
  I ⊆ indexSet p.1 ∧ indexSet p.1 ⊆ U ∧ J ⊆ indexSet p.2 ∧ indexSet p.2 ⊆ W

def tests (I J U W : Rows n) (δ : ℝ) (Z : Mat n) :=
  maximalRank Z I J δ ∧ maximalRank Z U J δ ∧ maximalRank Z I W δ ∧ maximalRank Z U W δ

theorem compact_tests (I J U W : Rows n) (δ B : ℝ) :
    IsCompact {Z : Mat n | ‖Z‖ ≤ B ∧ tests I J U W δ Z} := by
  have hb : IsCompact {Z : Mat n | ‖Z‖ ≤ B} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : Mat n) B
  exact hb.inter_right ((closed_rank I J δ).inter ((closed_rank U J δ).inter
    ((closed_rank I W δ).inter (closed_rank U W δ))))

def covers (I J U W : Rows n) (j : ℕ) :=
  I ⊆ U ∧ J ⊆ W ∧ I.card ≤ j ∧ J.card ≤ j ∧ j ≤ U.card ∧ j ≤ W.card

theorem large (ha : covers I J U W j) (hd : 0 < δ) (ht : tests I J U W δ Z) :
    ∃ p : Index n j × Index n j, ordered I J U W j p ∧ 0 < ‖wedge j Z p.1 p.2‖ := by
  obtain ⟨hi,hj,hu,hw,hU,hW⟩ := ha
  obtain ⟨h₀,h₁,h₂,h₃⟩ := ht
  obtain ⟨H,K,h,h',hh,k,k',hk,hr⟩ := full hi hj hu hw (h₀.rank hd).ge
    (by rw [h₁.rank hd,min_eq_right (hw.trans hU)])
    (by rw [h₂.rank hd,min_eq_left (hu.trans hW)])
    (by rw [h₃.rank hd];exact le_min hU hW)
  refine ⟨(H.orderEmbOfFin hh,K.orderEmbOfFin hk),?_,norm_pos_iff.mpr (index_det hr hh hk)⟩
  simp only [ordered,indexSet,Finset.image_orderEmbOfFin_univ]
  exact ⟨h,h',k,k'⟩

theorem uniform (n : ℕ) (B : ℝ) (hd : 0 < δ) :
    ∃ d > (0 : ℝ), ∀ j ≤ n, ∀ I J U W : Rows n, covers I J U W j →
      ∀ Z : Mat n, ‖Z‖ ≤ B → tests I J U W δ Z →
        ∃ p : Index n j × Index n j, ordered I J U W j p ∧ d ≤ ‖wedge j Z p.1 p.2‖ := by
  suffices ∀ᶠ d in 𝓝 (0 : ℝ), ∀ j ∈ Iic n, ∀ I J U W : Rows n, covers I J U W j →
      ∀ Z : Mat n, ‖Z‖ ≤ B → tests I J U W δ Z →
        ∃ p : Index n j × Index n j, ordered I J U W j p ∧ d ≤ ‖wedge j Z p.1 p.2‖ from
    ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (this.filter_mono nhdsWithin_le_nhds)).exists
  apply (eventually_all_finite (finite_Iic _)).mpr
  intro j hj
  simp only [eventually_all]
  intro I J U W ha
  let P := {p // ordered I J U W j p}
  have hp := uniform_positive_choice (compact_tests I J U W δ B)
    (fun p : P => fun Z => ‖wedge j Z p.val.1 p.val.2‖)
    (fun _ => (continuous_minor _ _).norm) (by
      intro Z hZ
      obtain ⟨p,ho,hn⟩ := large ha hd hZ.2
      exact ⟨⟨p,ho⟩,hn⟩)
  filter_upwards [hp] with d hd' Z hz ht
  obtain ⟨p,hp'⟩ := hd' Z ⟨hz,ht⟩
  exact ⟨p.val,p.property,hp'⟩

end Pivot
end Crossing

