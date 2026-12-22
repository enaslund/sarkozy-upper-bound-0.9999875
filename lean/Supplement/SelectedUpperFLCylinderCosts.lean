module

public import Supplement.SelectedUpperFLCylinderGeometry

/-! Exposure and occupancy prices for every candidate free-edge cover in the FL22 certificate. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.FL.Certificate

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD

set_option synthInstance.maxSize 8192

theorem exposure (r : Data) :
    cmpEx D.halfGraph (F r) (witV (W r)) (witW (W r)) (X r) (Y r) = fee r := by
  have masked (s : Finset Idx) (g : Edge → Prop) [DecidablePred g] (q : Idx → Bool)
      (h : ∀ k, g (edgeAt k) ↔ q k) :
      ((s.image edgeAt).filter g).card = (s.filter fun k => q k).card := by
    rw [filter_image,card_image_of_injective _ edge_inj]
    exact congrArg Finset.card (filter_congr fun k _ => h k)
  have innerC (g : Edge → Prop) [DecidablePred g] (q : Fin 42 → Bool)
      (h : ∀ t, g (internalAt t) ↔ q t) :
      (D.halfGraph.E.filter g).card = (univ.filter fun t => q t).card := by
    rw [half_eq,filter_image,card_image_of_injective _ internal_inj]
    exact congrArg Finset.card (filter_congr fun t _ => h t)
  have split (b : Idx → Bool) :
      ((univ.filter (fun k => alive r k)).filter (fun k => b k)).card =
        (univ.filter (fun k => alive r k && b k)).card := by
    congr 1
    ext j
    simp
  unfold cmpEx fee edgesIn edgesBetween
  rw [free_edges]
  change _+_+(_+_)+(_+_) = _+_+(_+_)+(_+_)
  refine congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) (congrArg₂ (·+·) ?_ ?_)) (congrArg₂ (·+·) ?_ ?_)
  · exact (masked _ _ _ (fun k => wit_left r (left k))).trans (split _)
  · exact (masked _ _ _ (fun k => wit_right r (right k))).trans (split _)
  · apply innerC
    intro t
    rw [Bool.and_eq_true]
    exact and_congr (wit_left r _) (wit_left r _)
  · apply innerC
    intro t
    rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact or_congr (and_congr (wit_left r _) (site_mem _ _)) (and_congr (site_mem _ _) (wit_left r _))
  · apply innerC
    intro t
    rw [Bool.and_eq_true]
    exact and_congr (wit_right r _) (wit_right r _)
  · apply innerC
    intro t
    rw [Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true]
    exact or_congr (and_congr (wit_right r _) (site_mem _ _)) (and_congr (site_mem _ _) (wit_right r _))

set_option synthInstance.maxSize 8192

theorem occupancy (r : Data) :
    cmpOc D.halfGraph (F r) (witV (W r)) (witW (W r)) (X r) (Y r) ≤ 73728 := by
  have hF : F r ⊆ allEdges := sdiff_subset
  have hd : ∀ i : Site, cmpHx allEdges i ≤ 5 ∧ cmpHz allEdges i ≤ 5 := by decide +kernel
  have hx (v : Site) : cmpHx (F r) v ≤ 5 :=
    (card_le_card (show univ.filter (fun j => (v,j) ∈ F r) ⊆ univ.filter (fun j => (v,j) ∈ allEdges) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hj).2⟩)).trans (hd v).1
  have hz (v : Site) : cmpHz (F r) v ≤ 5 :=
    (card_le_card (show univ.filter (fun i => (i,v) ∈ F r) ⊆ univ.filter (fun i => (i,v) ∈ allEdges) from
      fun i hi => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hi).2⟩)).trans (hd v).2
  have factor (h k d : ℕ) (hh : h ≤ 5) (hd : d ≤ 5) (hk : k ≤ d) :
      (2:ℝ)^(h+(d-k))*av k ≤ 1024 := by
    have h4 : k ≤ 5 := hk.trans hd
    have ha : av k ≤ (2:ℝ)^k := by interval_cases k <;> norm_num [av]
    calc _ ≤ (2:ℝ)^(h+(d-k))*2^k := mul_le_mul_of_nonneg_left ha (by positivity)
         _ = (2:ℝ)^(h+d) := by rw [←pow_add]; congr 1; omega
         _ ≤ _ := (pow_le_pow_right₀ (by norm_num) (by omega : h+d ≤ 10)).trans (by norm_num)
  have hsum (C : Finset Site) (a : Site → ℝ) (ha : ∀ v, a v ≤ 1024) : ∑ v ∈ C, a v ≤ 18432 := by
    have hc : (C.card:ℝ) ≤ 18 := by exact_mod_cast (card_le_univ C).trans_eq half_card
    calc _ ≤ ∑ _v ∈ C, (1024:ℝ) := sum_le_sum fun v _ => ha v
         _ = C.card*1024 := by rw [sum_const,nsmul_eq_mul]
         _ ≤ _ := by linarith
  have cover (C : Finset Site) (h : Site → ℕ) (hh : ∀ i, h i ≤ 5) :
      ∑ i ∈ C, (2:ℝ)^(h i)*av (nbrCount D.halfGraph C i) ≤ 18432 := by
    apply hsum
    intro v
    have hc := (coverRow_nbrCount_le D.halfGraph C v).trans (half_degree v)
    simpa only [Nat.sub_self,Nat.add_zero] using factor (h v) _ _ (hh v) hc (le_refl _)
  have rest (C : Finset Site) (h : Site → ℕ) (hh : ∀ i,h i ≤ 5) :
      ∑ i ∈ C, (2:ℝ)^(h i+(rowsDeg0 D.halfGraph i-nbrCount D.halfGraph C i))*av (nbrCount D.halfGraph C i) ≤ 18432 :=
    hsum _ _ fun i => factor _ _ _ (hh i) (half_degree i) (coverRow_nbrCount_le D.halfGraph C i)
  unfold cmpOc
  exact (add_le_add (add_le_add (add_le_add (cover _ _ hx) (rest _ _ hx)) (cover _ _ hz)) (rest _ _ hz)).trans (by norm_num)
end Sarkozy.RecordInduction.UpperPrime.FL.Certificate
