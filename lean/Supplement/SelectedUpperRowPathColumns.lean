module

public import Supplement.SelectedUpperRowPathReference

/-! Count every signed final-coordinate extension. Each target already has
at most one middle pin and receives at most two new distinct roots. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
open Finset Sarkozy.Labellings Sarkozy.JointRows Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

def sites : Fin 3→Finset (Fin 3) := ![{2},∅,{0}]
def siteSign (j : Fin 3) : ℤ := if j=0 then -1 else 1
abbrev Site (j : Fin 3) := ↥(sites j)
abbrev Nbr (D : Fin 3→Fin 3→ℤ) (j : Fin 3) := ↥(pinNY D j)

noncomputable def oldSet (b : Y p) (j : Fin 3) :=
  admissible (fun i : Site j=>b i.val) (fun _=>siteSign j) (M b)

theorem allowed_old (h3 : p%4=3) (b : Y p) (j : Fin 3) : allowed b j=oldSet b j := by
  ext u
  simp only [oldSet,admissible,mem_filter,mem_univ,true_and,Subtype.forall]
  fin_cases j
  · change (u∈source b) ↔ u∉M b ∧ _
    simp only [source,mem_filter,mem_univ,true_and]
    rw [chi_rev h3 u (b 2)]; simp [sites,siteSign]; omega
  · change u∈freeSet b ↔ u∉M b ∧ _; simp [freeSet,sites]
  · change u∈sink b ↔ u∉M b ∧ _; simp [sink,sites,siteSign]

noncomputable def allRoots (b x : Y p) (D : Fin 3→Fin 3→ℤ) (j : Fin 3) : Site j ⊕ Nbr D j→ZMod p :=
  Sum.elim (fun i=>b i.val) (fun i=>x i.val)
noncomputable def rootSigns (D : Fin 3→Fin 3→ℤ) (j : Fin 3) : Site j ⊕ Nbr D j→ℤ :=
  Sum.elim (fun _=>siteSign j) (fun i=>quadraticChar (ZMod p) ((D i.val j:ℤ):ZMod p))
noncomputable def targets (b x : Y p) (D : Fin 3→Fin 3→ℤ) (j : Fin 3) :=
  admissible (allRoots b x D j) (rootSigns (p:=p) D j) (M b ∪ univ.image x)

theorem target_mem (h3 : p%4=3) (b x : Y p) (D : Fin 3→Fin 3→ℤ)
    (hD : ∀ i j,D i j=0 ∨ D i j=1 ∨ D i j= -1) (j : Fin 3) (u : ZMod p) :
    u∈targets b x D j ↔ u∈allowed b j ∧ (∀ i,x i≠u) ∧
      ∀ i,D i j≠0 → quadraticChar (ZMod p) ((D i j:ZMod p)*(u-x i))=1 := by
  rw [allowed_old h3]
  simp only [targets,oldSet,admissible,mem_filter,mem_univ,true_and,mem_union,not_or,mem_image,not_exists,
    Sum.forall,allRoots,rootSigns,Sum.elim_inl,Sum.elim_inr,Subtype.forall,pinNY]
  constructor
  · rintro ⟨⟨a,d⟩,o,n⟩; refine ⟨⟨a,o⟩,d,?_⟩
    intro i hi; exact (pin_cond_iff ((hD i j).resolve_left hi) _).mpr (n i hi)
  · rintro ⟨⟨a,o⟩,d,n⟩; refine ⟨⟨a,d⟩,o,?_⟩
    intro i hi; exact (pin_cond_iff ((hD i j).resolve_left hi) _).mp (n i hi)

theorem roots_injective (b x : Y p) (hb : Function.Injective b) (hx : x∈support b) (D : Fin 3→Fin 3→ℤ) (j : Fin 3) :
    Function.Injective (allRoots b x D j) := by
  have H := (support_iff ..).mp hx
  have away := ((FoldProduct.rowOK_iff ..).mp H.1).1
  have ne (a d : Fin 3) : x a≠b d := fun e=>away a (mem_image.mpr ⟨d,mem_univ _,e.symm⟩)
  rintro (a|a) (d|d) e
  · exact congrArg Sum.inl (Subtype.ext (hb e))
  · exact (ne _ _ e.symm).elim
  · exact (ne _ _ e).elim
  · exact congrArg Sum.inr (Subtype.ext (H.2 e))

omit [Fact p.Prime] in
private theorem count_constants : ∀ k : Fin 4, gradedA k ≤ 2 ∧ gradedB k ≤ 3 ∧ (2:ℝ)^k.val≤8 := by
  intro k; fin_cases k <;> norm_num [gradedA,gradedB]

theorem column_count (hp : 10^14≤p) (W : WeilBound (ZMod p)) {I : Type} [Fintype I] [DecidableEq I]
    (β : I→ZMod p) (hβ : Function.Injective β) (s : I→ℤ) (hs : ∀ i,s i=1 ∨ s i= -1) (E : Finset (ZMod p))
    (hE : ∀ i,β i∈E) (hk : Fintype.card I≤3) (hz : E.card≤6) :
    let v := (2:ℝ)^(Fintype.card I)*(admissible β s E).card
    (p:ℝ)-3*√p≤v ∧ v≤(p:ℝ)+3*√p := by
  intro v
  have B := extension_bounds W β hβ s hs E hE
  rw [ZMod.card] at B
  obtain ⟨a,b,c⟩ := count_constants ⟨Fintype.card I,by omega⟩
  change (2:ℝ)^(Fintype.card I)≤8 at c
  have c' : (E.card:ℝ)≤6 := by exact_mod_cast hz
  have cost := mul_le_mul c c' (Nat.cast_nonneg _) (by norm_num)
  have A := mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg (p:ℝ))
  have hpR : (10:ℝ)^14≤p := by exact_mod_cast hp
  have H : (51:ℝ) ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith only [hpR])
  change gradedA (Fintype.card I)*√(p:ℝ)≤2*√(p:ℝ) at A
  change gradedB (Fintype.card I)≤3 at b
  dsimp only [v]; constructor <;> linarith only [B.1,B.2,A,b,cost,H]

theorem target_counts (hp : 10^14≤p) (W : WeilBound (ZMod p)) (b x : Y p) (hb : Function.Injective b) (hx : x∈support b)
    (D : Fin 3→Fin 3→ℤ) (hD : ∀ i j,D i j=0 ∨ D i j=1 ∨ D i j= -1) (deg : ∀ j,(pinNY D j).card≤2) (j : Fin 3) :
    let v := (2:ℝ)^((sites j).card+(pinNY D j).card)*(targets b x D j).card
    (p:ℝ)-3*√p≤v ∧ v≤(p:ℝ)+3*√p := by
  have hk : Fintype.card (Site j ⊕ Nbr D j)=(sites j).card+(pinNY D j).card := by simp [Site,Nbr]
  have hsites : ∀ j,(sites j).card≤1 := by decide +kernel
  have hz : (M b∪univ.image x).card ≤ 6 := (card_union_le _ _).trans (by have := card_middle b; have := card_image_le (s:=univ) (f:=x); simp only [card_univ,Fintype.card_fin] at *; omega)
  have H := column_count hp W _ (roots_injective b x hb hx D j) (rootSigns (p:=p) D j)
    (fun i=>by cases i with
      | inl i=>dsimp [rootSigns,siteSign]; split <;> simp
      | inr i=>exact pin_char_pm ((hD i.val j).resolve_left ((mem_filter.mp i.property).2)))
    (M b∪univ.image x) (fun i=>by cases i with
      | inl i=>exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
      | inr i=>exact mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (by rw [hk]; exact add_le_add (hsites j) (deg j)) hz
  dsimp only at H ⊢; rw [hk] at H; exact H

theorem old_counts (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p) (hb : Function.Injective b) (j : Fin 3) :
    let v := (2:ℝ)^(sites j).card*(allowed b j).card
    (p:ℝ)-3*√p≤v ∧ v≤(p:ℝ)+3*√p := by
  have hsites : ∀ j,(sites j).card≤1 := by decide +kernel
  have H := column_count hp W (fun i : Site j=>b i.val) (hb.comp Subtype.val_injective) (fun _=>siteSign j)
    (fun _=>by unfold siteSign; split <;> simp) (M b) (fun i=>mem_image_of_mem _ (mem_univ _))
    (by rw [Fintype.card_coe]; have := hsites j; omega) ((card_middle b).trans (by decide))
  dsimp only at H ⊢; rw [Fintype.card_coe] at H; rw [allowed_old h3]; exact H

end Sarkozy.RecordInduction.UpperPrime.JointRows.ReservedFold.Path
