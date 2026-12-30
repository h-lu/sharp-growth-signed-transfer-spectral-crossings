module

public import Proofs.CofactorExpand

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n m k j i : ℕ} {G : Groups n} {P : Passage n k} {A Y : Path n}
  {X Z : Mat n} {v : Vec n} {ξ : Fin k → ℝ}
  {a b t x y x₀ l ε τ σ M g c B C D R r δ K μ p u s : ℝ}
open Real Matrix

theorem realMat.det_im (h : realMat Z) : Z.det.im = 0 := by
  rw [← Complex.conj_eq_iff_im,RingHom.map_det]
  congr 1
  ext i j
  exact Complex.conj_eq_iff_im.mpr (h i j)

theorem positiveMinors.entry (h : positiveMinors Z δ) (i j : Fin n) : δ ≤ (Z i j).re := by
  let I : Index n 1 := .ofStrictMono (fun _ => i) (by intro s t hs;omega)
  let J : Index n 1 := .ofStrictMono (fun _ => j) (by intro s t hs;omega)
  have hm := h.2 1 ⟨le_rfl,(Nat.zero_le _).trans_lt i.isLt⟩ I J
  change δ ≤ (Z.submatrix I J).det.re at hm
  rw [Matrix.det_fin_one] at hm
  exact hm

namespace Passage
variable {d : ℕ}

theorem real_deleteAt (hd : P.offset+d < n) (hm : realMat P.connector) (r : Fin (d+1)) :
    realMat (P.deleteAt d r.val) := by
  rw [deleteAt_eq hd r]
  exact fun _ _ => hm _ _

theorem deleteAt_pos (hd : P.offset+d < n) (hd' : 0 < d) (hm : positiveMinors P.connector δ)
    (r : Fin (d+1)) : δ ≤ (P.deleteAt d r.val).det.re := by
  rw [deleteAt_eq hd r]
  exact hm.2 _ ⟨hd',by omega⟩ (Fin.castLEOrderEmb (by omega : d ≤ n))
    ((OrderEmbedding.ofStrictMono r.succAbove (Fin.strictMono_succAbove r)).trans (bandIdx hd))

theorem real_alternation (hd : P.offset+d < n) (hm : realMat P.connector) :
    realVec (P.alternation d) := by
  intro i
  change (if _ then _ else _ : ℂ).im = 0
  split
  · rename_i h
    have he := (real_deleteAt hd hm ⟨i.val-P.offset,Nat.lt_succ_of_le h.2⟩).det_im
    rw [← Complex.conj_eq_iff_im] at he ⊢
    simp only [map_mul,map_pow,map_neg,map_one,he]
  exact Complex.zero_im

def minorInput (P : Passage n k) (i : ℕ) : Vec n := unit (P.alternation (P.G.before i).card)

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem minor_prepared (hd : 0 < δ) (hm : positiveMinors P.connector δ)
    (hi : i ≤ P.starIndex) :
    realVec (P.minorInput i) ∧ ‖P.minorInput i‖ = 1 ∧ supported P.E (P.minorInput i) ∧
    act (rows P.connector (P.G.before i)) (P.minorInput i) = 0 ∧
    P.amplitude i (P.minorInput i) ≠ 0 := by
  let d := (P.G.before i).card
  have hf : P.offset+d < n := hp.band_fits hi
  let t : Fin n := ⟨d,by omega⟩
  have hmem : t ∈ P.G.part i := by
    rw [Groups.mem_part,hp.groups.part_eq,P.G.q_eq]
    exact ⟨le_rfl,Nat.lt_add_of_pos_right (hp.groups.size_pos (hi.trans_lt hp.star_lt))⟩
  have hh := hd.trans_le (bordered_pos hf hm t rfl)
  rw [hp.det_action] at hh
  have ht : act P.connector (P.alternation d) t ≠ 0 := by
    intro he
    rw [he,mul_zero,Complex.zero_re] at hh
    exact lt_irrefl _ hh
  have hn : P.alternation d ≠ 0 := by
    intro he
    apply ht
    simp [he,act]
  have hv := (real_alternation hf hm.1).unit
  refine ⟨hv,unit_norm hn,(P.alternation_support d).smul _,?_,?_⟩
  · rw [minorInput,unit,act_scale,act_restrict]
    suffices he : restrictVec (act P.connector (P.alternation d)) (P.G.before i) = 0 by
      rw [he,smul_zero]
    ext j
    have hj : j.val.val < d := (hp.groups.before_eq _ _).mp (Groups.mem_before.mp j.property)
    have he := bordered_zero hf j.val hj
    rw [hp.det_action] at he
    exact (mul_eq_zero.mp he).resolve_left (by simp)
  rw [amplitude,minorInput,unit,act_scale,act_restrict]
  apply smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hn))
  exact fun he => ht (congrArg (fun z : Vect (P.G.part i) => z ⟨t,hmem⟩) he)

end bounded
end Passage
end Crossing
