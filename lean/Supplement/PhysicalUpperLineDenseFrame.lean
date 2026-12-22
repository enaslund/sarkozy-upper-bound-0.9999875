module

public import Supplement.PhysicalUpperLineDenseGramPrices
public import Supplement.PhysicalUpperLineDensePhysical

/-! Synthesis on the actual dense half law for every restriction of the
common star dictionary, including the 72 observed features. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge
open Finset Sarkozy.SpectralC Sarkozy.SpectralD Sarkozy.Labellings Sarkozy.PartV
open scoped BigOperators ComplexConjugate symmDiff
variable {p : ℕ} [Fact p.Prime]
private theorem sizes_checked : ∀ v, (if isRL v then listingRL else listingLR).all
    (fun S => decide (S.card≤5))=true := by decide +kernel

theorem sizes (v : Fin 3) (S : dictionary v) : 2≤S.val.card ∧ S.val.card≤5 :=
  ⟨(mem_filter.mp (dictionary_subset v S.property)).2,of_decide_eq_true
    (List.all_eq_true.mp (sizes_checked v) _ (List.mem_toFinset.mp S.property))⟩

variable (v : Fin 3) (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)

private theorem mixed (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (i : I)
    (S : dictionary v) (h h' : ZMod p → ℂ) (hh : meanC h'=0) :
    ‖∑ x,((halfLaw hn).weight x:ℂ)*(conj (kerMap (featKer (dictionary v) (.inl i)) h x)*
      kerMap (featKer (dictionary v) (.inr S)) h' x)‖≤gramPrice p*√(l2sq h)*√(l2sq h') := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps _ (chart_nonempty hn)
  obtain ⟨s2,s5⟩ := sizes v S
  have hp2 : p≠2 := by omega
  by_cases e : i∈S.val
  · have t := feat_vert_star_mem_entry hp2 h3 w _ h0 h1 hi hj (dictionary v) i S s2 e h h' hh
    exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mixed_in_price hp s2 s5)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · have t := feat_vert_star_out_entry hp2 h3 w _ h0 h1 hi hj (dictionary v) i S (card_pos.mp (by omega)) e h h' hh
    exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mixed_out_price hp s2 s5)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem gram_entry (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (a b : I ⊕ dictionary v) (hab : a≠b) (h h' : ZMod p→ℂ) (hh : meanC h=0) (hh' : meanC h'=0) :
    ‖∑ x,((halfLaw hn).weight x:ℂ)*(conj (kerMap (featKer (dictionary v) a) h x)*
      kerMap (featKer (dictionary v) b) h' x)‖≤gramPrice p*√(l2sq h)*√(l2sq h') := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps _ (chart_nonempty hn)
  have hp2 : p≠2 := by omega
  rcases a with i|S <;> rcases b with j|T
  · have t := feat_vert_vert_entry hp2 h3 _ h0 h1 hi hj (dictionary v) (fun e=>hab (congrArg Sum.inl e)) h h' hh'
    exact t.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (singleton_price hp)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  · exact mixed v hn hp h3 w i T h h' hh'
  · rw [←Complex.norm_conj,map_sum]
    simp only [map_mul,Complex.conj_ofReal,RingHomCompTriple.comp_apply,RingHom.id_apply]
    convert mixed v hn hp h3 w j S h' h hh using 1
    · congr 1;exact sum_congr rfl fun x _=>by ring
    · ring
  · have ne : S.val≠T.val := fun e => hab (congrArg Sum.inr (Subtype.ext e))
    obtain ⟨j,hj'⟩ := symmDiff_nonempty.mpr ne
    obtain ⟨s2,s5⟩ := sizes v S
    obtain ⟨t2,t5⟩ := sizes v T
    have hST : (S.val ∆ T.val).card≤10 :=
      (card_le_card (symmDiff_le_sup : S.val ∆ T.val ⊆ S.val ∪ T.val)).trans
        ((card_union_le _ _).trans (by omega))
    have z := feat_star_star_entry hp2 h3 w _ h0 h1 hi hj (dictionary v) S T
      (card_pos.mp (by omega)) (card_pos.mp (by omega)) ne hj' (pivot_density hp w hn j) h h' hh'
    have I5 : (S.val ∩ T.val).card≤5 := (card_le_card inter_subset_left).trans s5
    exact z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pair_price hp s2 t2 s5 t5 I5 hST) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

theorem synthesis_on {K : Type} [Fintype K] [DecidableEq K] (e : K ↪ I ⊕ dictionary v)
    (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (f : K→ZMod p→ℂ) (hf : ∀ a,meanC (f a)=0) :
    (∑ x,(halfLaw hn).weight x*‖∑ a,kerMap (featKer (dictionary v) (e a)) (f a) x‖^2)
      ≤ (1+((Fintype.card K-1:ℕ):ℝ)*gramPrice p)*∑ a,l2sq (f a) := by
  obtain ⟨h0,h1,hi,hj⟩ := graphWeight_hyps _ (chart_nonempty hn)
  apply synthesis_bound _ _ (fun _ _=>gramPrice p) (fun _ _=>gramPrice_nonnegative p) (fun _ _=>rfl) _ _ _ f hf
  · intro a
    rw [←sum_erase_add _ _ (mem_univ a)]
    simp only [ite_true,add_zero]
    have H (j) (hj : j∈univ.erase a) : (if a=j then 0 else gramPrice p)=gramPrice p :=
      ite_eq_right (Ne.symm (mem_erase.mp hj).1)
    simp only [sum_congr rfl H,sum_const,card_erase_of_mem (mem_univ a),card_univ,nsmul_eq_mul,le_refl]
  · intro a h hh
    exact feat_diag (by omega) h3 _ h0 h1 hi hj (dictionary v)
      (fun S hS=>card_pos.mp ((by decide : 0<2).trans_le (sizes v ⟨S,hS⟩).1)) (e a) h hh
  · intro a b hab h h' hh hh'
    exact gram_entry v hn hp h3 w (e a) (e b) (fun x=>hab (e.injective x)) h h' hh hh'

end Sarkozy.RecordInduction.UpperRepair.DenseMerge
