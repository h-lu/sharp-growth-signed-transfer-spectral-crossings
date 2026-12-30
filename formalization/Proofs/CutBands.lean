module

public import Proofs.DualRoots
public import Proofs.RootBasis

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
variable {i j : ℕ} {G : Groups n} {u : Fin n → ℂ} {g : ℝ}

def gapBound (G : Groups n) (Y : Mat n) (g : ℝ) : Prop :=
  G.cuts fun i => g ≤ alpha Y (G.q i - 1) - alpha Y (G.q i)

def band (G : Groups n) (Y : Mat n) (i : ℕ) : Set ℂ :=
  {z | ∃ k : Fin n, G.group k = i ∧ alpha Y k = z.re}

def bands (G : Groups n) (Y : Mat n) (i : ℕ) := projector Y (band G Y i)

theorem compare (hG : G.valid) (hs : gapBound G Y g) (k l : Fin n)
    (h : G.group k < G.group l) : g ≤ alpha Y k - alpha Y l := by
  have hi : G.group k < G.last := by
    have := hG.group_lt l
    unfold Groups.last
    omega
  have hk := (hG.head_eq (G.group k) k).mp le_rfl
  have hl : G.q (G.group k) ≤ l.val := le_of_not_gt fun he =>
    h.not_ge ((hG.head_eq _ _).mpr he)
  have hq := hG.q_lt hi
  refine (hs _ hi).trans (sub_le_sub ?_ ?_)
  · exact alpha_anti Y k.isLt (show G.q (G.group k)-1 < n by omega) (by omega)
  exact alpha_anti Y hq l.isLt hl

theorem same_group (hG : G.valid) (_hg : 0 < g) (hs : gapBound G Y g) (k l : Fin n)
    (h : |alpha Y k - alpha Y l| < g) : G.group k = G.group l := by
  rcases lt_trichotomy (G.group k) (G.group l) with he|he|he
  · exact ((compare hG hs k l he).not_gt (lt_of_le_of_lt (le_abs_self _) h)).elim
  · exact he
  rw [abs_sub_comm] at h
  exact ((compare hG hs l k he).not_gt (lt_of_le_of_lt (le_abs_self _) h)).elim

theorem band_iff (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g) (i : ℕ) (k : Fin n)
    (he : alpha Y k = z.re) : z ∈ band G Y i ↔ G.group k = i := by
  constructor
  · rintro ⟨l,hl,hy⟩
    exact (same_group hG hg hs k l (by rwa [he,hy,sub_self,abs_zero])).trans hl
  exact fun h => ⟨_,h,he⟩

theorem root_index (hz : z ∈ roots Y) : ∃ k : Fin n, alpha Y k = z.re := by
  obtain ⟨u,hu,ho⟩ := ordered_labels Y
  rw [← hu,Multiset.mem_map] at hz
  obtain ⟨k,_,rfl⟩ := hz
  exact ⟨k,hu.alpha_eq ho k⟩

theorem covers (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g)
    (hz : z ∈ roots Y) : ∃! i, i ∈ Finset.range G.count ∧ z ∈ band G Y i := by
  obtain ⟨k,hk⟩ := root_index hz
  exact ⟨G.group k, ⟨Finset.mem_range.mpr (hG.group_lt _),k,rfl,hk⟩,
    fun j hj => ((band_iff hG hg hs j k hk).mp hj.2).symm⟩

theorem band_roots (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g)
    (hu : labels Y u) (ho : Antitone fun k => (u k).re) (i : ℕ) :
    inRegion Y (band G Y i) = (G.part i).val.map u := by
  classical
  rw [inRegion,← hu, Multiset.filter_map,Groups.part, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun k _ => band_iff hG hg hs i k (hu.alpha_eq ho k)

def slot (G : Groups n) (i : ℕ) : Fin (G.size i) ↪ Fin n where
  toFun k := ⟨(G.before i).card+k.val, by
    have := G.q_le i
    rw [Groups.q_eq] at this
    omega⟩
  inj' := fun k l h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem slots (hG : G.valid) (i : ℕ) :
    Finset.univ.map (slot G i) = G.part i := by
  ext t
  rw [Finset.mem_map,Groups.mem_part,hG.part_eq,Groups.q_eq]
  constructor
  · rintro ⟨k,_,rfl⟩
    change (G.before i).card ≤ (G.before i).card+k.val ∧
      (G.before i).card+k.val < _
    omega
  rintro ⟨h,h'⟩
  refine ⟨⟨t.val-(G.before i).card,by omega⟩,Finset.mem_univ _,Fin.ext ?_⟩
  exact Nat.add_sub_of_le h


theorem band_part (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g) (i : ℕ) :
    ((inRegion Y (band G Y i)).map Complex.re).sort (· ≥ ·) =
    ((parts Y).drop (G.before i).card).take (G.size i) := by
  obtain ⟨u,hu,ho⟩ := ordered_labels Y
  rw [band_roots hG hg hs hu ho, ← slots hG, Finset.map_val, Multiset.map_map,
    Multiset.map_map,hu.parts_eq ho]
  let v := fun k => (u (slot G i k)).re
  trans List.ofFn v
  · have hp : Antitone v := fun j k h => ho (Nat.add_le_add_left h (G.before i).card)
    apply List.Perm.eq_of_pairwise (le := (· ≥ ·)) (fun _ _ _ _ a b => le_antisymm b a)
      (Multiset.pairwise_sort ..) (List.pairwise_ofFn.mpr (fun _ _ hij => hp hij.le))
    apply Multiset.coe_eq_coe.mp
    rw [Multiset.sort_eq,tuple_multiset]
    rfl
  apply List.ext_getElem
  · have := G.q_le i
    rw [Groups.q_eq] at this
    simp only [List.length_take,List.length_drop,List.length_ofFn]
    omega
  intro k hk hk'
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  rfl

theorem band_card (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g) (i : ℕ) :
    (inRegion Y (band G Y i)).card = G.size i := by
  obtain ⟨u,hu,ho⟩ := ordered_labels Y
  rw [band_roots hG hg hs hu ho, Multiset.card_map]
  rfl

end Spectral
end Crossing

