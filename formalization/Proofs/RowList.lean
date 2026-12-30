module

public import Proofs.RowWeight

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

variable {n i j k m : ℕ} {G : Groups n} {T : Terminal n}
  {a c b M L g F H₀ C K ε x y t p μ δ ρ M₂ : ℝ} {A P : Path n}
variable {W : ℕ → ℝ} {o : Gauge} {Z : Mat n}
open Real Matrix Replacement
variable {σ C₀ C₁ D R s r κ : ℝ}
variable {l j₁ j₂ : Fin n}
open BlockFlows

namespace Groups
variable {w : ℕ → ℝ}

def orderedRows (G : Groups n) (Z : Mat n) : Prop :=
  ∀ i < G.count, ∀ j < i, ∀ u ∈ rowSV (rows Z (G.part j)), ∀ v ∈ rowSV (rows Z (G.part i)), v ≤ u

def byRow (G : Groups n) (Z : Mat n) (w : ℕ → ℝ) (i : ℕ) :=
  ((rowSV (rows Z (G.part i))).sort (· ≥ ·)).map (fun a => w i * a)

def chain (G : Groups n) (Z : Mat n) (w : ℕ → ℝ) (j : ℕ) :=
  (List.range j).flatMap (G.byRow Z w)

theorem chain_succ (G : Groups n) (Z : Mat n) (w : ℕ → ℝ) (j : ℕ) :
    G.chain Z w (j+1) = G.chain Z w j ++ G.byRow Z w j := by
  simp only [chain,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem chain_length (G : Groups n) (Z : Mat n) (w : ℕ → ℝ) (j : ℕ) :
    (G.chain Z w j).length = (G.before j).card := by
  induction j with
  | zero => simp [chain,before]
  | succ j ih =>
    rw [chain_succ,List.length_append,ih,byRow,List.length_map,Multiset.length_sort,rowSV_card,
      Fintype.card_coe]
    exact (G.q_eq j).symm

theorem chain_weight (hg : G.valid) (Z : Mat n) (w : ℕ → ℝ) (l : Fin n)
    (hm : G.group l < j) (h₁ : l.val < (G.chain Z w j).length)
    (h₂ : l.val < (G.chain Z (fun _ => 1) j).length) :
    (G.chain Z w j)[l.val] = w (G.group l) * (G.chain Z (fun _ => 1) j)[l.val] := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [chain_succ] at h₁ h₂ ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hl|hl
    · have hx (f) : l.val < (G.chain Z f j).length := by
        rw [chain_length];exact (hg.before_eq _ _).mp hl
      rw [List.getElem_append_left (hx _),List.getElem_append_left (hx _)]
      exact ih hl _ _
    have hx (f) : (G.chain Z f j).length ≤ l.val := by
      rw [chain_length];exact ((hg.part_eq _ _).mp hl).1
    rw [List.getElem_append_right (hx _),List.getElem_append_right (hx _)]
    simp only [byRow, List.getElem_map, chain_length,hl,one_mul]

theorem chain_multiset (hw : ∀ i < G.count, 0 < w i) (hj : j ≤ G.count) (Z : Mat n) :
    (G.chain Z w j : Multiset ℝ) = ∑ i ∈ Finset.range j, rowSV (rows (G.dilate w * Z) (G.part i)) := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    rw [chain_succ,← Multiset.coe_add,ih (by omega),Finset.sum_range_succ,rows_dilate,
      rowSV_smul _ (hw j hj).le,byRow,← Multiset.map_coe,Multiset.sort_eq]


theorem chain_sorted (hZ : G.orderedRows Z) (hw : ∀ i < G.count, 0 < w i)
    (ha : AntitoneOn w (Iio G.count)) :
    (G.chain Z w G.count).Pairwise (· ≥ ·) := by
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro i hi
    exact (Multiset.pairwise_sort ..).map _ (fun _ _ hle =>
      mul_le_mul_of_nonneg_left hle (hw i (List.mem_range.mp hi)).le)
  apply List.pairwise_lt_range.imp_of_mem
  intro j i hj hi hji u hu v hv
  obtain ⟨a,ha',rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb',rfl⟩ := List.mem_map.mp hv
  rw [Multiset.mem_sort] at ha' hb'
  exact mul_le_mul (ha (List.mem_range.mp hj) (List.mem_range.mp hi) hji.le)
    (hZ i (List.mem_range.mp hi) j hji _ ha' _ hb') (rowSV_nonneg hb') (hw j (List.mem_range.mp hj)).le

theorem chain_eq (hg : G.valid) (hZ : G.orderedRows Z) (hd : G.diag (Z*Zᴴ) = Z*Zᴴ)
    (hw : ∀ i < G.count, 0 < w i) (ha : AntitoneOn w (Iio G.count)) :
    G.chain Z w G.count = (List.range n).map (Crossing.sv (G.dilate w * Z)) := by
  rw [← rowSV_sorted]
  apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ h₁ h₂ => le_antisymm h₂ h₁)
    (chain_sorted hZ hw ha) (Multiset.pairwise_sort ..)
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq, chain_multiset hw le_rfl,rowSV_parts hg (diag_dilate hd w)]

theorem sv_weight (hg : G.valid) (hZ : G.orderedRows Z) (hd : G.diag (Z*Zᴴ) = Z*Zᴴ)
    (hw : ∀ i < G.count, 0 < w i) (ha : AntitoneOn w (Iio G.count)) (l : Fin n) :
    Crossing.sv (G.dilate w * Z) l = w (G.group l) * Crossing.sv Z l := by
  have h₁ := chain_eq hg hZ hd hw ha
  have h₂ := chain_eq hg hZ hd (w := fun _ => 1) (fun _ _ => one_pos)
    (fun _ _ _ _ _ => le_rfl)
  have hu : G.dilate (fun _ => 1) = 1 := by simp [dilate]
  rw [hu,one_mul] at h₂
  have h := chain_weight hg Z w l (hg.group_lt _) (by simp [h₁])
    (by simp [h₂])
  simpa only [h₁,h₂,List.getElem_map,List.getElem_range] using h

end Groups
end Crossing

