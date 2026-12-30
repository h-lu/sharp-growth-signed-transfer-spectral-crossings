module

public import Proofs.Incident
public import Proofs.RectangleLaw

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

theorem decreasingLosses.entry {L : ℕ → EReal} (hL : decreasingLosses m L)
    (hi : i ≤ m) : L i = ⊤ ∨ ∃ u : ℝ, 0 ≤ u ∧ L i = (u : EReal) := by
  by_cases ht : L i = ⊤
  · exact Or.inl ht
  have hn := (hL.2 i hi).1
  have he := EReal.coe_toReal ht ((bot_lt_iff_ne_bot.mpr (by simp : (0:EReal) ≠ ⊥)).trans_le hn).ne'
  exact Or.inr ⟨_,by rw [← he,← EReal.coe_zero,EReal.coe_le_coe_iff] at hn;exact hn,he.symm⟩

theorem prefix_maximum (out : Side n) {L : ℕ → EReal} (hL : decreasingLosses m L)
    (hk : k ≤ m) (hw : ∃ i ≤ k, L i ≠ ⊤) :
    ∃ i ≤ k, ∃ u : ℝ, L i = (u : EReal) ∧ 0 ≤ u ∧
      prefixMax out L k = ((out.a i-u : ℝ) : EReal) ∧
      ∀ j ≤ k, ∀ r : ℝ, L j = (r : EReal) → out.a j-r ≤ out.a i-u := by
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun i => (out.a i : EReal) - L i) (Finset.nonempty_range_iff.mpr (by omega))
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hle (j) (hj : j ≤ k) := hm j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rcases hL.entry (hi'.trans hk) with h|⟨u,hu,hu'⟩
  · obtain ⟨j,hj,hj'⟩ := hw
    obtain ⟨r,_,hr⟩ := (hL.entry (hj.trans hk)).resolve_left hj'
    have h₀ := hle j hj
    rw [hr,← EReal.coe_sub,h,EReal.sub_top] at h₀
    exact False.elim ((EReal.bot_lt_coe _).not_ge h₀)
  refine ⟨i,hi',u,hu',hu,?_,?_⟩
  · rw [EReal.coe_sub,← hu']
    apply IsGreatest.csSup_eq
    refine ⟨⟨i,hi',rfl⟩,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact hle _ hj
  intro j hj r hr
  have h₀ := hle j hj
  rwa [hr,hu',← EReal.coe_sub,← EReal.coe_sub,EReal.coe_le_coe_iff] at h₀

theorem Side.valid.cut_error (ho : out.valid ε τ B) {L : ℕ → EReal}
    (hL : decreasingLosses out.G.last L) (hk : k ≤ out.G.last)
    (hw : finiteError (L k) 0 x) :
    ∃ s t : ℝ, prefixMax out L out.G.last = (s : EReal) ∧
      prefixMax out L k = (t : EReal) ∧ |s-t| ≤ x := by
  obtain ⟨w,hw,hx⟩ := hw
  have hn : L k ≠ ⊤ := by rw [hw];exact EReal.coe_ne_top _
  obtain ⟨i,hi,u,hu,hu',hs,hS⟩ := prefix_maximum out hL le_rfl ⟨k,hk,hn⟩
  obtain ⟨j,hj,v,hv,_,ht,hT⟩ := prefix_maximum out hL hk ⟨k,le_rfl,hn⟩
  refine ⟨_,_,hs,ht,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (hS j (hj.trans hk) v hv))]
  rcases le_total i k with h|h
  · exact (sub_nonpos.mpr (hT i h u hu)).trans ((abs_nonneg _).trans hx)
  have ha := ho.2.1 (hk.trans_lt ho.1.last_lt) (hi.trans_lt ho.1.last_lt) h
  linarith [(le_abs_self _).trans hx,hT k le_rfl w hw]

theorem maximalRank.near_lower (hm : maximalRank Z I J δ) (hd : 0 < δ) (hc : J.card ≤ I.card)
    (hz : invBound Z B) (he : (δ+B)*‖z-cutVec z J‖ ≤ δ/2 * ‖z‖) :
    δ/2 * ‖z‖ ≤ ‖act (rows Z I) z‖ := by
  have hl := hm.tall hd hc (restrictVec (cutVec z J) J)
  rw [(cut_supported z J).norm_restrict,act_rect Z _ (cut_supported z J)] at hl
  have h₁ := mul_le_mul_of_nonneg_left (norm_le_norm_sub_add z (cutVec z J)) hd.le
  have h₂ := norm_le_norm_sub_add (act (rows Z I) (cutVec z J)) (act (rows Z I) z)
  rw [norm_sub_rev,act,act,← map_sub,← act] at h₂
  have h₃ := (act_rows_le Z I (z-cutVec z J)).trans (hz.upper _)
  unfold act at *
  linarith

theorem small_loss (hg : G.valid) (hz : invBound Z B) (hb : 0 < B) (he : 0 < ε)
    (hv : v ≠ 0) (hi : i ≤ G.last) (hc : 0 < c)
    (hl : c*‖v‖ ≤ ‖act (rows Z (G.headRows i)) v‖) :
    finiteError (lossList G Z ε v i) 0 (|log (c/B)| * ε) := by
  have hp := norm_pos_iff.mpr hv
  have hm := kerRows.inf_lower hz hb (unit v) (G.headRows i)
  rw [norm_act_unit] at hm
  have h₀ : c/B ≤ kernelDistance G Z v i := by
    rw [div_le_iff₀ hb,mul_comm]
    exact (le_div_iff₀ hp).mpr hl |>.trans hm
  have h₁ := (kernel_mono G Z v hi).trans_eq (kernel_last hg hz.1 hv)
  have h₂ := (div_pos hc hb).trans_le h₀
  rw [lossList,logWeight,ite_eq_right h₂.ne',← EReal.coe_neg]
  refine ⟨_,rfl,?_⟩
  rw [sub_zero,abs_neg,abs_mul,abs_of_pos he,mul_comm ε]
  apply mul_le_mul_of_nonneg_right _ he.le
  exact abs_le.mpr ⟨(neg_abs_le _).trans (log_le_log (div_pos hc hb) h₀),
    (log_nonpos h₂.le h₁).trans (abs_nonneg _)⟩
end Crossing

