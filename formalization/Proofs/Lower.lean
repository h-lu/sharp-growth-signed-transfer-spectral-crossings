module

public import Proofs.BorderVolume
public import Proofs.SimpleExamples
public import Proofs.SharpAdvance

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Border
open Matrix
variable {n j m : ℕ} {A B : Mat n} {z w : ℂ} {v : Vec n}
  {F : Path n} {ε s ρ M L a b x r : ℝ}

theorem restrict {a' b' : ℝ} (h : admissible m s M L ρ a b F)
    (hl : a ≤ a') (hr : b' ≤ b) (hab : a' < b') :
    admissible m s M L ρ a' b' F := by
  by_cases hs : s ≤ 1
  · have sub := Icc_subset_Icc hl hr
    refine ⟨hab.le,by linarith [h.2.1],?_,fun x hx => h.2.2.2 _ (sub hx)⟩
    have h0 := h.2.2.1
    rw [regular,ite_eq_left hs] at h0 ⊢
    refine ⟨h0.1.mono sub,?_,?_⟩
    · intro j hj x hx
      rw [Nat.eq_zero_of_le_zero hj,iteratedDerivWithin_zero]
      exact h.2.2.1.bound _ (sub hx)
    · simpa only [iteratedDerivWithin_zero] using
        (fun x (hx : x ∈ Icc a' b') y (hy : y ∈ Icc a' b') => h0.2.2 x (sub hx) y (sub hy))
  exact Exceptional.restrict_class h (lt_of_not_ge hs) hl hr hab

theorem base (h : jointFamily m s) (hm : 2 ≤ m) (hs : s ∈ Ioc (0:ℝ) 2)
    (hj : j ∈ Ico 1 m) : lowerFamily m m j s := by
  obtain ⟨G,M,ρ,c,C,K,γ,u,hM,hρ,hc,_,_,_,_,_,hg⟩ := h
  refine ⟨G,-1,1,M,5/2,ρ,c,⟨by omega,le_rfl,hs.1,hs.2,hM.le,by norm_num,hρ⟩,
    by norm_num,hc,?_⟩
  unfold nearZero
  filter_upwards [hg] with ε hh
  exact ⟨restrict hh.1 le_rfl (by norm_num) (by norm_num),
    fun t ht => hh.2.1 _ ⟨ht.1,ht.2.trans (by norm_num)⟩,hh.2.2.2.1 j hj⟩

theorem extend_spec {c d : ℝ} {l : ℕ} (hj : j ≤ n) (he : 0 < ε) (hab : a < b)
    (hF : regular s M a b F) (hs : sharp F ε c d j b a)
    (h : (l = j ∧ r ≤ -M) ∨ (l = j+1 ∧ M ≤ r)) :
    sharp (extend r F) ε c d l b a := by
  unfold sharp at *
  have hf := hF.continuous
  rcases h with ⟨rfl,hr⟩|⟨rfl,hr⟩
  · rw [extend_S_low (fun x hx => hr.trans (neg_le_neg (hF.bound x hx))) hab.le hj]
    linarith [grow_low r hab.le hf hj he]
  · rw [extend_S_high (fun x hx => (hF.bound x hx).trans hr) hab.le hf hj]
    linarith [grow_high r hab.le hf hj he]

theorem extend_lower {l : ℕ} (h : lowerFamily n m j s) (hj : j ≤ n)
    (hl : l = j ∨ l = j+1) : lowerFamily (n+1) m l s := by
  obtain ⟨G,a,b,M,L,ρ,c,⟨hm,hn,hs,hs',hM,hL,hr⟩,hab,hc,hg⟩ := h
  obtain ⟨r,hr',hside⟩ : ∃ r : ℝ, M+2*ρ < ‖(r:ℂ)‖ ∧
      ((l = j ∧ r ≤ -M) ∨ (l = j+1 ∧ M ≤ r)) := by
    let R := M+2*ρ+1
    have hR : 0 < R := by unfold R;positivity
    rcases hl with hx|hx
    · refine ⟨-R,?_,Or.inl ⟨hx,?_⟩⟩
      · rw [Complex.norm_real,norm_neg,Real.norm_of_nonneg hR.le]
        unfold R;linarith
      · unfold R;linarith
    · refine ⟨R,?_,Or.inr ⟨hx,?_⟩⟩
      · rw [Complex.norm_real,Real.norm_of_nonneg hR.le]
        unfold R;linarith
      · unfold R;linarith
  obtain ⟨D,hD,hd⟩ := Smooth.fixed_regular (F := fun _ => r • enlarge 1 (0 : Mat n))
    contDiff_const hab ⟨hs,hs'⟩
  refine ⟨fun ε => extend r (G ε),a,b,D+‖place n‖*M,L,ρ,c,
    ⟨hm,by omega,hs,hs',by positivity,hL,hr⟩,hab,hc,?_⟩
  unfold nearZero
  filter_upwards [hg,near_pos] with ε hh he
  obtain ⟨⟨_,hlen,hf,hcap⟩,hreal,hsharp⟩ := hh
  refine ⟨⟨hab.le,hlen,?_,?_⟩,fun x hx => extend_real r (hreal x hx),
    extend_spec hj he hab hf hsharp hside⟩
  · rw [extend_eq]
    exact hd.add (hf.map hab (place n)) hab
  · intro x hx
    exact enlarge_cap (hcap x hx) hm ((add_le_add_left (hf.bound x hx) _).trans_lt hr')

theorem extend_all {p : ℕ} (hn : p ≤ n) (hp : 2 ≤ p)
    (h : ∀ i ∈ Ico 1 p, lowerFamily p m i s) :
    ∀ i ∈ Ico 1 n, lowerFamily n m i s := by
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    rintro i ⟨hi,hi'⟩
    by_cases hu : i < k
    · exact extend_lower (ih i ⟨hi,hu⟩) hu.le (Or.inl rfl)
    · exact extend_lower (ih (k-1) ⟨by omega,by omega⟩) (by omega) (Or.inr (by omega))

end Border

theorem growthLower (n m : ℕ) (s : ℝ) (hn : 2 ≤ n) (hm : m ∈ Icc 1 n)
    (hs : s ∈ Ioc 0 2) :
    (∀ j ∈ Ico 1 n, lowerFamily n m j s) ∧ (n = m → jointFamily m s) := by
  constructor
  · by_cases h : m = 1
    · subst m
      refine Border.extend_all hn le_rfl ?_
      rintro j ⟨hj,hj'⟩
      rw [show j = 1 by omega]
      exact Spin.lower hs
    · have h2 : 2 ≤ m := by have := hm.1;omega
      exact Border.extend_all hm.2 h2 (fun j hj => Border.base (sharpAdvance m s h2 hs) h2 hs hj)
  · intro he
    exact sharpAdvance m s (he ▸ hn) hs

end Crossing
