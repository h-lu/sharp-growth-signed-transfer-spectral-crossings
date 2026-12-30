module

public import Proofs.PassageReturns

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

namespace Passage
variable {d r : ℕ}

def deleteAt (P : Passage n k) (d r : ℕ) : Mat d :=
  Matrix.of fun i j =>
    entryAt P.connector i.val (P.offset + if j.val < r then j.val else j.val+1)

def alternation (P : Passage n k) (d : ℕ) : Vec n :=
  WithLp.toLp 2 fun t : Fin n =>
    if t ∈ P.E ∧ t.val-P.offset ≤ d then
      (-1 : ℂ)^(t.val-P.offset) * (P.deleteAt d (t.val-P.offset)).det
    else 0

def bandIdx (hd : P.offset + d < n) : Index n (d+1) :=
  .ofStrictMono (fun i => ⟨P.offset+i.val,by omega⟩) (by
    intro a b h
    exact Nat.add_lt_add_left h P.offset)

theorem band_val (hd : P.offset + d < n) (i : Fin (d+1)) :
    (bandIdx hd i).val = P.offset+i.val := rfl

theorem deleteAt_eq (hd : P.offset + d < n) (r : Fin (d+1)) :
    P.deleteAt d r = P.connector.submatrix (Fin.castLEOrderEmb (by omega : d ≤ n))
      ((OrderEmbedding.ofStrictMono r.succAbove (Fin.strictMono_succAbove r)).trans (bandIdx hd)) := by
  ext i j
  have hs : (r.succAbove j).val = if j.val < r.val then j.val else j.val+1 := by
    split_ifs with hj
    · rw [Fin.succAbove_of_castSucc_lt r j hj]
      rfl
    rw [Fin.succAbove_of_le_castSucc r j (le_of_not_gt hj)]
    rfl
  change entryAt P.connector i.val (P.offset + if j.val < r.val then j.val else j.val+1) =
    P.connector (Fin.castLE (by omega) i) (bandIdx hd (r.succAbove j))
  unfold entryAt
  rw [← hs,dite_eq_left (show i.val < n by omega),dite_eq_left (show P.offset+(r.succAbove j).val < n by omega)]
  rfl

namespace bounded
variable (hp : P.bounded M g)
include hp

theorem offset_size : P.offset + P.G.size P.G.last = n :=
  (P.G.q_eq P.G.last).symm.trans hp.groups.q_last

theorem mem_E (t : Fin n) : t ∈ P.E ↔ P.offset ≤ t.val := by
  rw [E,Groups.mem_part,hp.groups.part_eq,hp.groups.q_last]
  exact and_iff_left t.isLt

theorem band_fits (hi : i ≤ P.starIndex) : P.offset+(P.G.before i).card < n := by
  apply lt_of_lt_of_eq _ hp.offset_size
  apply Nat.add_lt_add_left
  cases i with
  | zero => simpa using hp.groups.size_pos hp.groups.last_lt
  | succ i => exact Groups.below_reach (Nat.lt_trans (Nat.lt_succ_self i)
      (hi.trans_lt hp.star_lt)) (show i < P.starIndex from hi)

theorem q_pos (h : 0 < P.starIndex) : 0 < P.q :=
  (hp.groups.q_pos hp.groups.card_pos).trans_le (Groups.valid.between P.G h)

theorem first_pair (h : 0 < P.starIndex) : P.offset+1 < n := by
  have h₁ := hp.q_pos h
  have h₂ : P.offset+P.q < n := hp.band_fits le_rfl
  omega

theorem band_member (hd : P.offset+d < n) (i : Fin (d+1)) : bandIdx hd i ∈ P.E :=
  (hp.mem_E _).mpr (by rw [band_val];omega)

theorem alternation_val (hd : P.offset + d < n) (i : Fin (d+1)) :
    P.alternation d (bandIdx hd i) = (-1:ℂ)^i.val * (P.deleteAt d i.val).det := by
  change (if _ then _ else _) = _
  rw [ite_eq_left (show bandIdx hd i ∈ P.E ∧ (bandIdx hd i).val-P.offset ≤ d from
    ⟨hp.band_member hd i,by rw [band_val];omega⟩),band_val,Nat.add_sub_cancel_left]

end bounded
end Passage
end Crossing
