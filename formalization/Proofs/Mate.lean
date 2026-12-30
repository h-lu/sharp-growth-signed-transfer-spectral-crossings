module

public import Proofs.PairRegion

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

def mate (hG : G.valid) (k : Fin n) : Fin n :=
  ⟨(G.before (G.group k)).card + G.q (G.group k) - 1 - k.val, by
    have := (hG.part_eq _ k).mp rfl
    have := G.q_le (G.group k)
    omega⟩

@[simp] theorem mate_group (hG : G.valid) (k : Fin n) :
    G.group (mate hG k) = G.group k := by
  apply (hG.part_eq _ _).mpr
  have h := (hG.part_eq _ k).mp rfl
  unfold mate
  simp only
  omega

@[simp] theorem mate_mate (hG : G.valid) (k : Fin n) : mate hG (mate hG k) = k := by
  apply Fin.ext
  change (G.before (G.group (mate hG k))).card + G.q (G.group (mate hG k)) - 1 -
    (mate hG k).val = k.val
  rw [mate_group]
  have h := (hG.part_eq _ k).mp rfl
  unfold mate
  simp only
  omega

def swap (hG : G.valid) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm _ (mate_mate hG)

def first (G : Groups n) (k : Fin n) := k.val = (G.before (G.group k)).card

theorem shape.slot (h : shape G Y) (hG : G.valid) (k : Fin n) :
    (G.size (G.group k) = 1 ∧ mate hG k = k) ∨
    (G.size (G.group k) = 2 ∧ mate hG k ≠ k ∧
      (first G (mate hG k) ↔ ¬first G k) ∧ alpha Y k = alpha Y (mate hG k)) := by
  have hk := (hG.part_eq _ k).mp rfl
  have hq := G.q_eq (G.group k)
  have hm : (mate hG k).val = (G.before (G.group k)).card + G.q (G.group k) - 1 - k.val := rfl
  rcases h _ (hG.group_lt k) with h'|⟨h',he⟩
  · exact Or.inl ⟨h',Fin.ext (by omega)⟩
  refine Or.inr ⟨h',by intro h;have := congrArg Fin.val h;omega,?_,?_⟩
  · unfold first
    rw [mate_group]
    omega
  rcases (show (k.val = G.q (G.group k)-1 ∧ (mate hG k).val = G.q (G.group k)-2) ∨
      (k.val = G.q (G.group k)-2 ∧ (mate hG k).val = G.q (G.group k)-1) by omega)
    with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂,he]
  rw [h₁,h₂,he]

theorem shape.either (h : shape G Y) (hG : G.valid) (he : G.group l = G.group k) :
    l = k ∨ l = mate hG k := by
  have hl := (hG.part_eq _ l).mp he
  have hk := (hG.part_eq _ k).mp rfl
  have hs : G.size (G.group k) ≤ 2 := by
    rcases h _ (hG.group_lt k) with h|h <;> omega
  have hq := G.q_eq (G.group k)
  have hm : (mate hG k).val = (G.before (G.group k)).card + G.q (G.group k) - 1 - k.val := rfl
  by_cases e : l.val = k.val
  · exact Or.inl (Fin.ext e)
  exact Or.inr (Fin.ext (by omega))

theorem shape.same_re (h : shape G Y) (hG : G.valid) (he : G.group l = G.group k) :
    alpha Y l = alpha Y k := by
  rcases h.either hG he with rfl|rfl
  · rfl
  rcases h.slot hG k with h|h
  · rw [h.2]
  exact h.2.2.2.symm

theorem conj_options (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g)
    (hr : realMat Y) (h : shape G Y) (hu : labels Y u)
    (ho : Antitone fun k => (u k).re) (k : Fin n) :
    conj (u k) = u k ∨ conj (u k) = u (mate hG k) := by
  have hm := conj_root hr (hu.mem k)
  rw [←hu, Multiset.mem_map] at hm
  obtain ⟨l,_,hl⟩ := hm
  have he : G.group l = G.group k := same_group hG hg hs l k (by
    rw [hu.alpha_eq ho,hu.alpha_eq ho,hl,Complex.conj_re,sub_self,abs_zero];exact hg)
  rcases h.either hG he with rfl|rfl
  · exact Or.inl hl.symm
  exact Or.inr hl.symm

theorem conj_label (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g)
    (hr : realMat Y) (h : shape G Y) (hu : labels Y u)
    (ho : Antitone fun k => (u k).re) (k : Fin n) :
    conj (u k) = u (mate hG k) := by
  rcases conj_options hG hg hs hr h hu ho k with he|he
  · have hh := conj_options hG hg hs hr h hu ho (mate hG k)
    rw [mate_mate] at hh
    rcases hh with h'|h'
    · rw [he]
      exact Complex.ext (by rw [← hu.alpha_eq ho,← hu.alpha_eq ho,h.same_re hG (mate_group hG k)])
        ((Complex.conj_eq_iff_im.mp he).trans (Complex.conj_eq_iff_im.mp h').symm)
    rw [← h',starRingEnd_self_apply]
  exact he

end Spectral
end Crossing

