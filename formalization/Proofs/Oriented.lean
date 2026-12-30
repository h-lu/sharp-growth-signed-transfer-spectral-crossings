module

public import Proofs.Mate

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

open scoped Classical


def sector (G : Groups n) (k : Fin n) (Y : Mat n) : Set ℂ :=
  {z | z ∈ band G Y (G.group k) ∧ (G.size (G.group k) = 1 ∨ (first G k ↔ 0 < z.im))}

def poleProject (G : Groups n) (k : Fin n) (Y : Mat n) := projector Y (sector G k Y)

theorem sector_unique (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hz : z ∈ roots Y) (hk : z ∈ sector G k Y) (hl : z ∈ sector G l Y) : k = l := by
  obtain ⟨j,hj⟩ := root_index hz
  have h : G.group l = G.group k := ((band_iff hG hg hy.1.2 _ j hj).mp hl.1).symm.trans
    ((band_iff hG hg hy.1.2 _ j hj).mp hk.1)
  rcases hy.2.2.2.either hG h with rfl|rfl
  · rfl
  rcases hy.2.2.2.slot hG k with he|he
  · exact he.2.symm
  have ha := hk.2.resolve_left (by omega)
  have hb := hl.2.resolve_left (by rw [mate_group];omega)
  exact (not_iff_self (he.2.2.1.symm.trans (hb.trans ha.symm))).elim

theorem imag_ne (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hz : z ∈ roots Y) (hk : z ∈ band G Y (G.group k)) (h : G.size (G.group k) ≠ 1) :
    z.im ≠ 0 := by
  obtain ⟨u,hu,ho⟩ := ordered_labels Y
  rw [← hu, Multiset.mem_map] at hz
  obtain ⟨l,_,rfl⟩ := hz
  have he := (band_iff hG hg hy.1.2 _ l (hu.alpha_eq ho _)).mp hk
  have hne : mate hG l ≠ l := by
    rcases hy.2.2.2.slot hG l with h'|h'
    · exact (h (he ▸ h'.1)).elim
    exact h'.2.1
  intro hi
  have h' := conj_label hG hg hy.1.2 hy.2.1 hy.2.2.2 hu ho l
  rw [Complex.conj_eq_iff_im.mpr hi] at h'
  exact hne (hy.2.2.1.inj hu h'.symm)

theorem stable_sector (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (k : Fin n) : stable (sector G k) Y := by
  intro z hz
  have hb := stable_band hG hg hy.1.2 (G.group k) z hz
  by_cases hm : z ∈ band G Y (G.group k)
  · by_cases he : G.size (G.group k) = 1
    · filter_upwards [hb] with t ht
      intro h
      simp [sector,he,ht h]
    have hn := imag_ne hG hg hy hz hm he
    have hc : Tendsto (fun t : Mat n × ℂ => t.2.im) (𝓝 (Y,z)) (𝓝 z.im) :=
      (Complex.continuous_im.comp continuous_snd).tendsto _
    have hh : ∀ᶠ t : Mat n × ℂ in 𝓝 (Y,z), 0 < t.2.im ↔ 0 < z.im := by
      rcases hn.lt_or_gt with h|h
      · exact (hc.eventually_lt_const h).mono fun t ht => iff_of_false ht.not_gt h.not_gt
      exact (hc.eventually_const_lt h).mono fun t ht => iff_of_true ht h
    filter_upwards [hb,hh] with t ht ht'
    intro h
    simp only [sector,mem_ofPred_eq,ht h,ht']
  filter_upwards [hb] with t ht
  intro h
  simp [sector,ht h,hm]

theorem sector_root (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (k : Fin n) : ∃ z ∈ roots Y, alpha Y k = z.re ∧ z ∈ sector G k Y := by
  obtain ⟨u,hu,ho⟩ := ordered_labels Y
  let z := u k
  have hz := hu.mem k
  have he : alpha Y k = z.re := hu.alpha_eq ho k
  have hb : z ∈ band G Y (G.group k) := ⟨k,rfl,he⟩
  by_cases h : G.size (G.group k) = 1 ∨ (first G k ↔ 0 < z.im)
  · exact ⟨z,hz,he,hb,h⟩
  have hn : z.im ≠ 0 := imag_ne hG hg hy hz hb (fun he => h (Or.inl he))
  refine ⟨conj z,conj_root hy.2.1 hz,he,⟨k,rfl,he⟩,Or.inr ?_⟩
  rw [Complex.conj_im]
  have h' := fun h' => h (Or.inr h')
  rcases hn.lt_or_gt with h₁|h₁
  · simp [h₁, h₁.not_gt] at h' ⊢
    exact h'
  simp [h₁, h₁.not_gt] at h' ⊢
  exact h'


theorem oriented (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ) :
    ∃ u : Fin n → ℂ, labels Y u ∧ Antitone (fun k => (u k).re) ∧ ∀ k, u k ∈ sector G k Y := by
  choose u hu ha hm using sector_root hG hg hy
  have hi : Function.Injective u := by
    intro k l he
    exact sector_unique hG hg hy (hu k) (hm k) (he.symm ▸ hm l)
  refine ⟨u,?_,fun k l h => ?_,hm⟩
  · apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Finset.univ.nodup.map hi)).mpr
      intro z hz
      obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hz
      exact hu k
    simp [roots_card]
  dsimp only
  rw [← ha,← ha]
  exact alpha_anti Y k.isLt l.isLt h

theorem sector_of_label (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ)
    (hu : labels Y u) (hm : ∀ k, u k ∈ sector G k Y) (k l : Fin n) :
    u l ∈ sector G k Y ↔ l = k :=
  ⟨sector_unique hG hg hy (hu.mem l) (hm l), by rintro rfl;exact hm _⟩

theorem sector_splitting (hG : G.valid) (hg : 0 < g) (hy : Y ∈ pairRegion G M g δ) :
    splitting Finset.univ (poleProject G) Y := by
  obtain ⟨u,hu,_,hm⟩ := oriented hG hg hy
  refine ⟨fun k _ => (stable_sector hG hg hy k).smooth,?_,?_⟩
  · apply total Y Finset.univ (fun k => sector G k Y)
    intro z hz
    rw [←hu,Multiset.mem_map] at hz
    obtain ⟨k,_,rfl⟩ := hz
    exact ⟨k,⟨Finset.mem_univ _,hm _⟩,
      fun j hj => sector_unique hG hg hy (hu.mem k) hj.2 (hm k)⟩
  intro k _ l _
  split
  next h => subst l; exact idem _ _
  next h => exact disjoint Y (fun _ hz hk hl => h (sector_unique hG hg hy hz hk hl))

end Spectral
end Crossing

