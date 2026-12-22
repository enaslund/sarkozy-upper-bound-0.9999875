module

public import Supplement.SelectedUpperDoubleChamberGeometry
public import Supplement.SelectedUpperRectangleCount

/-! Joint degree control of the free-edge and internal-neighbour factors in the
two-layer chamber extraction. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.DoubleChamber

open Finset Sarkozy.Labellings Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD
set_option synthInstance.maxSize 8192

theorem cylinder_occupancy (c : Kind) (F : Finset (Site × Site)) (hF : F ⊆ E c)
    (V W X Y : Finset Site) :
    cmpOc (data c).halfGraph F V W X Y ≤ 73728 := by
  have hdeg : ∀ v : Site, cmpHx (E c) v ≤ ((data c).Nset v).card ∧ cmpHz (E c) v ≤ ((data c).Nset v).card := by
    rw [Nset_eq_edgeNeighbours (data c) (edge c) (mem_edge c)]
    cases c <;> decide +kernel
  have hx (v : Site) : cmpHx F v ≤ ((data c).Nset v).card :=
    (card_le_card (show univ.filter (fun j => (v,j) ∈ F) ⊆ univ.filter (fun j => (v,j) ∈ E c) from
      fun j hj => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hj).2⟩)).trans (hdeg v).1
  have hz (v : Site) : cmpHz F v ≤ ((data c).Nset v).card :=
    (card_le_card (show univ.filter (fun i => (i,v) ∈ F) ⊆ univ.filter (fun i => (i,v) ∈ E c) from
      fun i hi => mem_filter.mpr ⟨mem_univ _,hF (mem_filter.mp hi).2⟩)).trans (hdeg v).2
  have factor (v : Site) (h k d : ℕ) (hh : h ≤ ((data c).Nset v).card) (hd : d ≤ rowsDeg0 (data c).halfGraph v)
      (hk : k ≤ d) : (2:ℝ)^(h+(d-k))*av k ≤ 1024 := by
    have h6 := (hk.trans hd).trans (half_degree c v)
    have ha : av k ≤ (2:ℝ)^k := by interval_cases k <;> norm_num [av]
    have h10 := degree_budget c v
    calc _ ≤ (2:ℝ)^(h+(d-k))*2^k := mul_le_mul_of_nonneg_left ha (by positivity)
         _ = (2:ℝ)^(h+d) := by rw [←pow_add]; congr 1; omega
         _ ≤ _ := (pow_le_pow_right₀ (by norm_num) (by omega : h+d ≤ 10)).trans (by norm_num)
  have hsum (C : Finset Site) (a : Site → ℝ) (ha : ∀ v, a v ≤ 1024) : ∑ v ∈ C, a v ≤ 18432 := by
    have hc : (C.card:ℝ) ≤ 18 := by exact_mod_cast (card_le_univ C).trans_eq half_card
    calc _ ≤ ∑ _v ∈ C, (1024:ℝ) := sum_le_sum fun v _ => ha v
         _ = C.card*1024 := by rw [sum_const,nsmul_eq_mul]
         _ ≤ _ := by linarith
  have cover (C : Finset Site) (h : Site → ℕ) (hh : ∀ i, h i ≤ ((data c).Nset i).card) :
      ∑ i ∈ C, (2:ℝ)^(h i)*av (nbrCount (data c).halfGraph C i) ≤ 18432 := by
    apply hsum
    intro v
    have hc := coverRow_nbrCount_le (data c).halfGraph C v
    simpa only [Nat.sub_self,Nat.add_zero] using factor v (h v) _ _ (hh v) hc (le_refl _)
  have rest (C : Finset Site) (h : Site → ℕ) (hh : ∀ i, h i ≤ ((data c).Nset i).card) :
      ∑ i ∈ C, (2:ℝ)^(h i+(rowsDeg0 (data c).halfGraph i-nbrCount (data c).halfGraph C i))*av (nbrCount (data c).halfGraph C i) ≤ 18432 :=
    hsum _ _ fun i => factor i _ _ _ (hh i) (le_refl _) (coverRow_nbrCount_le (data c).halfGraph C i)
  unfold cmpOc
  exact (add_le_add (add_le_add (add_le_add (cover _ _ hx) (rest _ _ hx)) (cover _ _ hz)) (rest _ _ hz)).trans (by norm_num)

end Sarkozy.RecordInduction.UpperPrime.DoubleChamber
