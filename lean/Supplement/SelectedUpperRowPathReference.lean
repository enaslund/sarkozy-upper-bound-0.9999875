module

public import Supplement.SelectedUpperRowPathData

/-! The selected reference law is obtained by conditioning its three
independent pinned site laws, with total lost probability at most 15/p. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.Labellings Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

theorem coord_cap (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (i : Fin 3) (u : ZMod p) :
    (coord hp h3 W b i).weight u≤5/(p:ℝ) := by
  obtain ⟨⟨v,z⟩,H⟩ := pairs_nonempty hp h3 W b
  obtain ⟨hv,hz⟩ := mem_product.mp (mem_filter.mp H).1
  have a : (backward b z).card≤(source b).card := card_filter_le ..
  have c : (forward b v).card≤(sink b).card := card_filter_le ..
  have hp' : (10:ℝ)^14≤p := by exact_mod_cast hp
  have low : (p:ℝ)/4-5≤(allowed b i).card := by
    fin_cases i
    · exact (backward_card h3 W b z hz).1.trans (by exact_mod_cast a)
    · change (p:ℝ)/4-5≤((freeSet b).card:ℝ)
      have h := card_middle b
      rw [freeSet,card_compl,ZMod.card,Nat.cast_sub (by omega)]
      have hh : ((M b).card:ℝ)≤3 := by exact_mod_cast h
      linarith
    · exact (forward_card W b v hv).1.trans (by exact_mod_cast c)
  change (if u∈allowed b i then _ else 0)≤_
  split
  · rw [←one_div,div_le_div_iff₀ (by linarith : (0:ℝ)<(allowed b i).card) (by linarith : (0:ℝ)<p)]; linarith
  · positivity

noncomputable abbrev iid (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) := blockLaw (coord hp h3 W b)

theorem iid_box (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    iid hp h3 W b=FoldProduct.box (coord hp h3 W b 0) (coord hp h3 W b 1) (coord hp h3 W b 2) := by
  apply law_ext; intro x; rw [FoldProduct.box_weight]
  change (∏ i,(coord hp h3 W b i).weight (x i))=_
  rw [Fin.prod_univ_three]; ring

theorem iid_site (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hx : (iid hp h3 W b).weight x≠0) :
    ∀ i,x i∈allowed b i := by
  intro i; by_contra hi; apply hx
  change (∏ j,(coord hp h3 W b j).weight (x j))=0
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem iid_atom (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b x : Y p) (hx : x∈support b) :
    (iid hp h3 W b).weight x=∏ i,((allowed b i).card:ℝ)⁻¹ := by
  change (∏ j,(coord hp h3 W b j).weight (x j))=_
  apply prod_congr rfl; intro j _; exact ite_eq_left ((mem_filter.mp hx).2.2 j)

theorem reference_mass (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    1-15/(p:ℝ) ≤ prob (iid hp h3 W b) (fun x=>x∈support b) := by
  let μ := iid hp h3 W b
  let ν := coord hp h3 W b
  have E := FoldProduct.box_inside (ν 0) (ν 1) (ν 2) (coord_cap hp h3 W b 1) (coord_cap hp h3 W b 2)
  rw [←iid_box] at E
  have sum : prob μ (fun x=>x∈support b) + μ.expect (fun x=>FoldProduct.mark (FoldProduct.insideBad x))=1 := by
    rw [prob,←FiniteLaw.expect_add,←μ.expect_const 1]; unfold FiniteLaw.expect; apply sum_congr rfl; intro x _
    by_cases hx : μ.weight x=0
    · simp [hx]
    · have h := iid_site hp h3 W b x hx
      have eq : x∈support b ↔ Function.Injective x := by simp [support,h]
      simp only [Peyre.ind,FoldProduct.mark,FoldProduct.inside_iff,eq]; by_cases I : Function.Injective x <;> simp [I]
  change μ.expect _≤3*(5/(p:ℝ)) at E
  change 1-15/(p:ℝ)≤prob μ (fun x=>x∈support b)
  simp only [div_eq_mul_inv] at E ⊢
  linarith only [E,sum]

theorem reference_pos (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    0<prob (iid hp h3 W b) (fun x=>x∈support b) := by
  apply lt_of_lt_of_le _ (reference_mass hp h3 W b)
  have hp' : (10:ℝ)^14≤p := by exact_mod_cast hp
  rw [sub_pos,div_lt_iff₀ (by linarith : (0:ℝ)<p)]; linarith

theorem reference_cond (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) :
    ref hp h3 W b=condLaw (iid hp h3 W b) (fun x=>x∈support b) (reference_pos hp h3 W b) := by
  apply law_ext; intro x; rw [ref_weight]
  exact (Coll.condLaw_weight_of_const _ _ (support b) (fun _=>Iff.rfl) (fun a c ha hc=>(iid_atom hp h3 W b a ha).trans (iid_atom hp h3 W b c hc).symm) _ x).symm

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
