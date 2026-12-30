module

public import Proofs.Orbit

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

section Scalar
variable {a b c x h r : ℝ} {f g : ℝ → ℝ}

theorem hitLevel_le (hx : x ∈ Icc a b) (hr : r ≤ f x) :
    hitLevel a b f r ≤ (x : EReal) :=
  sInf_le (mem_image_of_mem _ (show x ∈ {x ∈ Icc a b | r ≤ f x} from ⟨hx,hr⟩))

theorem le_hitLevel {y : EReal}
    (hl : ∀ x ∈ Icc a b, r ≤ f x → y ≤ (x : EReal)) :
    y ≤ hitLevel a b f r := by
  apply le_sInf
  rintro _ ⟨x, ⟨hx, hfx⟩, rfl⟩
  exact hl x hx hfx

theorem hitLevel_top :
    hitLevel a b f r = ⊤ ↔ ∀ x ∈ Icc a b, f x < r := by
  constructor
  · intro ht x hx
    by_contra! h
    exact (EReal.coe_lt_top x).not_ge (ht ▸ hitLevel_le hx h)
  · intro h
    exact top_unique (le_hitLevel fun x hx hr => ((h x hx).not_ge hr).elim)

theorem approx.bracket_hit (hg : approx a b h f g) :
    bracket a b h g (hitLevel a b f 0) := by
  constructor
  · apply le_hitLevel
    intro x hx hr
    exact hitLevel_le hx (by linarith [(abs_le.mp (hg _ hx)).1])
  · apply le_hitLevel
    intro x hx hr
    exact hitLevel_le hx (by linarith [(abs_le.mp (hg _ hx)).2])

theorem firstZero.unique (hx : firstZero a b f x) {y : ℝ} (hy : firstZero a b f y) :
    x = y := by
  rcases lt_trichotomy x y with h|h|h
  · exact ((hy.2.2 _ ⟨hx.1.1,h⟩).ne hx.2.1).elim
  · exact h
  · exact ((hx.2.2 _ ⟨hy.1.1,h⟩).ne hy.2.1).elim

theorem firstZero.hit_eq (hx : firstZero a b f x) (hac : a < c) (hcx : c ≤ x) :
    hitLevel c b f 0 = (x : EReal) := by
  refine le_antisymm (hitLevel_le ⟨hcx, hx.1.2⟩ hx.2.1.ge) (le_hitLevel ?_)
  intro y hy hy'
  exact EReal.coe_le_coe_iff.mpr (le_of_not_gt fun h =>
    (hx.2.2 _ ⟨hac.trans_le hy.1,h⟩).not_ge hy')

theorem firstZero_of_hit (hac : a < c) (hf : ContinuousOn f (Icc c b))
    (hin : ∀ y ∈ Ioc a c, f y < 0) (hh : hitLevel c b f 0 = (x : EReal)) :
    firstZero a b f x := by
  let D := {y ∈ Icc c b | 0 ≤ f y}
  have hD : IsCompact D := (isCompact_Icc (a := c) (b := b)).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) (fun _ hy => hy.1)
  have hne : D.Nonempty := by
    by_contra h
    apply EReal.coe_ne_top x
    rw [← hh, hitLevel_top]
    exact fun y hy => lt_of_not_ge fun hy' => h ⟨y, hy, hy'⟩
  obtain ⟨z,hz⟩ := hD.exists_isLeast hne
  have he : hitLevel c b f 0 = (z : EReal) :=
    le_antisymm (hitLevel_le hz.1.1 hz.1.2) (le_hitLevel fun _ hy hy' =>
      EReal.coe_le_coe_iff.mpr (hz.2 ⟨hy,hy'⟩))
  have hzx := EReal.coe_eq_coe_iff.mp (he.symm.trans hh)
  subst z
  have hcx := hz.1.1.1
  have hxb := hz.1.1.2
  refine ⟨⟨hac.trans_le hcx, hxb⟩, ?_, ?_⟩
  · obtain ⟨y,hy,hy0⟩ := intermediate_value_Icc hcx
      (hf.mono (Icc_subset_Icc_right hxb))
      (show (0 : ℝ) ∈ Icc (f c) (f x) from ⟨(hin c ⟨hac,le_rfl⟩).le, hz.1.2⟩)
    have heq := le_antisymm hy.2 (hz.2 ⟨⟨hy.1,hy.2.trans hxb⟩,hy0.ge⟩)
    rwa [← heq]
  · intro y hy
    rcases le_total y c with h | h
    · exact hin y ⟨hy.1,h⟩
    · exact lt_of_not_ge fun h' => hy.2.not_ge (hz.2 ⟨⟨h,hy.2.le.trans hxb⟩,h'⟩)

end Scalar


variable {n : ℕ} {a a₀ b ε : ℝ} {A : Path n} {v : Vec n}

theorem entry.level_neg (hv : entry A ε a a₀ b v) (he : 0 < ε)
    (hA : IntegrableOn A (Icc a b)) : ∀ y ∈ Ioc a a₀, level A ε a v y < 0 := by
  intro y hy
  have hab := hv.1.le.trans hv.2.1
  have hp := radius_pos hab hA (left_mem_Icc.mpr hab)
    (show y ∈ Icc a b from ⟨hy.1.le, hy.2.trans hv.2.1⟩) hv.nonzero ε
  exact (Crossing.level_neg he hp).mpr (hv.2.2.2 y hy)

theorem levelBracket {n : ℕ} (A : Path n) (ε a a₀ b : ℝ) (v : Vec n)
    (he : 0 < ε) (hA : IntegrableOn A (Icc a b)) (hv : entry A ε a a₀ b v) :
    let f := level A ε a v
    let xe := hit A ε a a₀ b v
    (xe = ⊤ ↔ ∀ x ∈ Icc a₀ b, f x < 0) ∧
    (∀ x : ℝ, xe = (x : EReal) ↔ firstReturn A ε a b v x) ∧
    (∀ δ > (0 : ℝ), ∀ x : ℝ, xe = (x : EReal) ↔
      x ∈ Ioc a b ∧ ‖act (U A ε x a) (δ • v)‖ = δ ∧
      ∀ y ∈ Ioo a x, ‖act (U A ε y a) (δ • v)‖ < δ) ∧
    ∀ (g : ℝ → ℝ) (h : ℝ), 0 ≤ h → approx a₀ b h f g → bracket a₀ b h g xe := by
  have hab := hv.1.le.trans hv.2.1
  have hc := (level_cont hab hA (left_mem_Icc.mpr hab) hv.nonzero ε).mono
    (Icc_subset_Icc_left hv.1.le)
  have hh : ∀ x : ℝ, hit A ε a a₀ b v = (x : EReal) ↔ firstReturn A ε a b v x := by
    intro x
    refine ⟨fun h => (firstReturn_iff hab he hA hv.nonzero).mpr
      (firstZero_of_hit hv.1 hc (hv.level_neg he hA) h), ?_⟩
    exact fun h => ((firstReturn_iff hab he hA hv.nonzero).mp h).hit_eq
      hv.1 (hv.after h).le
  refine ⟨hitLevel_top, hh, ?_, fun _ _ _ hg => hg.bracket_hit⟩
  intro δ hδ x
  rw [hh x]
  simp only [firstReturn, radius, act_real_smul, norm_smul_of_nonneg hδ.le]
  have heq : ∀ y : ℝ, δ * y = δ ↔ y = 1 := fun y => by
    simpa using (mul_right_inj' hδ.ne' (b := y) (c := 1))
  have hlt : ∀ y : ℝ, δ * y < δ ↔ y < 1 := fun y => by
    simpa using (mul_lt_mul_iff_right₀ hδ (b := y) (c := 1))
  simp only [heq, hlt]

end Crossing

