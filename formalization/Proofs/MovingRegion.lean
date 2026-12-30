module

public import Proofs.SmoothCircle
public import Proofs.Matching
public import Proofs.CutBands

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator Matrix ComplexConjugate Topology
open MeasureTheory Filter Set
namespace Crossing

namespace Spectral
variable {n : ℕ} {Y X Z P : Mat n} {z w : ℂ} {v : Vec n} {s : Set ℂ}
variable {i j : ℕ} {G : Groups n} {u : Fin n → ℂ} {g : ℝ}

open Metric
open scoped Classical

def stable (f : Mat n → Set ℂ) (Y : Mat n) : Prop :=
  ∀ z ∈ roots Y, ∀ᶠ t in 𝓝 (Y,z),
    t.2 ∈ roots t.1 → (t.2 ∈ f t.1 ↔ z ∈ f Y)

theorem stable_band (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g) (i : ℕ) :
    stable (fun X => band G X i) Y := by
  intro z hz
  have he : ∀ᶠ t in 𝓝 (Y,z), ∀ k : Fin n,
      alpha t.1 k = t.2.re → alpha Y k = z.re := by
    apply eventually_all.mpr
    intro k
    by_cases h : alpha Y k = z.re
    · exact Eventually.of_forall fun _ _ => h
    have hc : Continuous (fun t : Mat n × ℂ => alpha t.1 k - t.2.re) :=
      ((continuous_alpha k.isLt).comp continuous_fst).sub
        (Complex.continuous_re.comp continuous_snd)
    exact ((hc.tendsto (Y,z)).eventually_ne (sub_ne_zero.mpr h)).mono
      fun _ hu h' => (hu (sub_eq_zero.mpr h')).elim
  filter_upwards [he] with t ht
  intro hu
  constructor
  · rintro ⟨k,hk,he⟩
    exact ⟨k,hk,ht k he⟩
  intro h
  obtain ⟨k,hk⟩ := root_index hu
  exact ⟨k,(band_iff hG hg hs i k (ht k hk)).mp h,hk⟩

theorem root_neighborhood {r : ℝ} (hr : 0 < r) (Y : Mat n) :
    ∀ᶠ X in 𝓝 Y, ∀ w ∈ roots X, ∃ z ∈ roots Y, dist w z < r := by
  obtain ⟨u,hu⟩ := labels_exists Y
  filter_upwards [((continuous_rootCost u).tendsto Y).eventually
    (gt_mem_nhds (show rootCost u Y < r from (rootCost_self hu).trans_lt hr))] with X hx
  obtain ⟨v,hv,he⟩ := rootCost_attained u X
  intro w hw
  rw [← hv,Multiset.mem_map] at hw
  obtain ⟨k,_,rfl⟩ := hw
  refine ⟨_,hu.mem k,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact (norm_le_pi_norm (u-v) k).trans_lt (he ▸ (show rootCost u X < r from hx))

theorem small_radius {f : Mat n → Set ℂ} (h : stable f Y) :
    ∃ r > (0:ℝ), (∀ z ∈ roots Y, ∀ w ∈ roots Y, z ≠ w → 2*r < dist z w) ∧
      ∀ z ∈ roots Y, ∀ X : Mat n, dist X Y < r →
        ∀ w ∈ roots X, dist w z < r → (w ∈ f X ↔ z ∈ f Y) := by
  let I := (roots Y).toFinset
  have h₁ : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ I, ∀ w ∈ I, z ≠ w → 2*r < dist z w := by
    refine (eventually_all_finset I).mpr fun z _ => (eventually_all_finset I).mpr fun w _ => ?_
    by_cases he : z = w
    · exact Eventually.of_forall fun _ h' => (h' he).elim
    have hp := dist_pos.mpr he
    exact ((eventually_lt_nhds (half_pos hp)).filter_mono nhdsWithin_le_nhds).mono
      fun r hr _ => by linarith
  have h₂ : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ z ∈ I, ∀ X : Mat n, dist X Y < r →
        ∀ w ∈ roots X, dist w z < r → (w ∈ f X ↔ z ∈ f Y) := by
    refine (eventually_all_finset I).mpr fun z hz => ?_
    obtain ⟨a,ha,ht⟩ := Metric.eventually_nhds_iff.mp (h z (Multiset.mem_toFinset.mp hz))
    filter_upwards [(eventually_lt_nhds ha).filter_mono nhdsWithin_le_nhds] with r hr
    intro X hx w hw he
    exact ht (y := (X,w)) (by rw [Prod.dist_eq];exact (max_lt hx he).trans hr) hw
  obtain ⟨r,hr,h₁',h₂'⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (h₁.and h₂)).exists
  exact ⟨r,hr,fun _ hz _ hw => h₁' _ (Multiset.mem_toFinset.mpr hz) _
    (Multiset.mem_toFinset.mpr hw),fun _ hz => h₂' _ (Multiset.mem_toFinset.mpr hz)⟩


theorem stable.smooth {f : Mat n → Set ℂ} (h : stable f Y) :
    ContDiffAt ℝ 2 (fun X => projector X (f X)) Y := by
  obtain ⟨r,hr,hd,hf⟩ := small_radius h
  let I := (inRegion Y (f Y)).toFinset
  have hI : ∀ z, z ∈ I ↔ z ∈ roots Y ∧ z ∈ f Y := fun _ => by simp [I,inRegion]
  have ha : ∀ z ∈ I, avoids Y z r := by
    intro z hz u hu hm
    rw [mem_sphere] at hu
    by_cases he : u = z
    · rw [he,dist_self] at hu
      exact hr.ne hu
    linarith [hd u hm z ((hI z).mp hz).1 he]
  refine (ContDiffAt.sum (s := I) (f := fun z X => projector X (ball z r))
    (fun z hz => circle_ct hr (ha z hz))).congr_of_eventuallyEq ?_
  filter_upwards [root_neighborhood hr Y,ball_mem_nhds Y hr] with X hx hX
  apply test X
  intro w hw v hv
  obtain ⟨z,hz,hwz⟩ := hx _ hw
  have huni : ∀ u ∈ I, u ≠ z → w ∉ ball u r := by
    intro u hu he h'
    have hl := hd u ((hI u).mp hu).1 z hz he
    have ht := dist_triangle u w z
    rw [dist_comm u w] at ht
    exact hl.not_ge (ht.trans (by linarith [mem_ball.mp h']))
  rw [act_sum,project _ hw hv]
  by_cases h' : z ∈ f Y
  · rw [ite_eq_left ((hf z hz X hX w hw hwz).mpr h'),Finset.sum_eq_single_of_mem z
      ((hI z).mpr ⟨hz,h'⟩), project _ hw hv,ite_eq_left (mem_ball.mpr hwz)]
    intro u hu he
    rw [project _ hw hv,ite_eq_right (huni u hu he)]
  rw [ite_eq_right (mt (hf z hz X hX w hw hwz).mp h')]
  symm
  apply Finset.sum_eq_zero
  intro u hu
  have he : u ≠ z := fun he => h' (he ▸ ((hI u).mp hu).2)
  rw [project _ hw hv,ite_eq_right (huni u hu he)]

theorem bands_smooth (hG : G.valid) (hg : 0 < g) (hs : gapBound G Y g) (i : ℕ) :
    ContDiffAt ℝ 2 (fun X => bands G X i) Y :=
  (stable_band hG hg hs i).smooth

end Spectral
end Crossing

