module

public import Supplement.SelectedOrdinaryJointTraces

/-! Conditional moving-root energy on one genuine four-pin cell. The fifteen
distinct root sets each supply one diagonal contribution to the moment. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
open Finset Sarkozy.Labellings Sarkozy.Target Sarkozy.SecondOrder Sarkozy.ExtractionK
variable {p : ℕ} [Fact p.Prime]

noncomputable def enum {b : Flat p} (hb : Function.Injective b) (i : I) : Fin 4 ≃ Roots b i :=
  (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (pin_degree hb i))).symm
noncomputable abbrev root {b : Flat p} (hb : Function.Injective b) (i : I) (k : Fin 4) : ZMod p := enum hb i k
noncomputable abbrev orient {b : Flat p} (hb : Function.Injective b) (i : I) (k : Fin 4) : ℤ := pins b i (root hb i k)
noncomputable abbrev w {b : Flat p} (hb : Function.Injective b) (i : I) (k : Fin 4) : ℤ :=
  dir b i (enum hb i k)

theorem root_inj {b : Flat p} (hb : Function.Injective b) (i : I) : Function.Injective (root hb i) :=
  Subtype.val_injective.comp (enum hb i).injective
theorem root_mem {b : Flat p} (hb : Function.Injective b) (i : I) (k : Fin 4) : root hb i k∈M b :=
  pin_mem b i _ (mem_filter.mp (enum hb i k).property).2
theorem w_pm {b : Flat p} (hb : Function.Injective b) (i : I) (k : Fin 4) :
    w hb i k=1 ∨ w hb i k= -1 := pin_char_pm (pin_pm hb i (enum hb i k))

theorem cell_cond {b : Flat p} (hb : Function.Injective b) (i : I) : A b i =
    univ.filter (fun x=>x∉M b ∧ ∀k,quadraticChar (ZMod p) ((orient hb i k:ZMod p)*(x-root hb i k))=1) := by
  ext x
  simp only [A,pinAllowed,mem_filter,mem_univ,true_and,and_congr_right_iff]
  intro _
  constructor
  · intro h k;exact h _ (mem_filter.mp (enum hb i k).property).2
  · intro h t nz
    let j : Roots b i := ⟨t,mem_filter.mpr ⟨mem_univ _,nz⟩⟩
    simpa only [orient,root,Equiv.apply_symm_apply,j] using h ((enum hb i).symm j)

theorem cell_adm {b : Flat p} (hb : Function.Injective b) (i : I) :
    A b i=admissible (root hb i) (w hb i) (M b) := by
  rw [eq_admissible hb i]
  ext x
  simp only [admissible,mem_filter,mem_univ,true_and,and_congr_right_iff]
  intro _
  constructor
  · intro h k;exact h (enum hb i k)
  · intro h k;simpa only [root,w,Equiv.apply_symm_apply] using h ((enum hb i).symm k)

theorem score_energy_raw (odd : p≠2) (moving : MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i j : I) (t : ZMod p) (out : t∉M b) (pos : (A b j).Nonempty) :
    ∑v∈A b j,(score (root hb i) (w hb i) t v)^2 ≤ (15+(2:ℝ)^4*6000*(1/√(p:ℝ))*15^2)/16 := by
  classical
  let y := root hb i
  let B := w hb i
  have outside (k : Fin 4) : t≠y k := fun eq=>out (eq ▸ root_mem hb i k)
  have a (s : Ind) : |(sig B s:ℝ)|=1 := by exact_mod_cast abs_sig B (w_pm hb i) s
  have e (s : Ind) : (sig B s:ℝ)^2=1 := by rw [←sq_abs,a];norm_num
  have h := moving_root_conditional moving odd (by decide : 4≤10) (root hb j) (root_inj hb j)
    (fun k=>(orient hb j k:ZMod p)) (M b) (fun s : Ind=>R y t s) (R_inj y (root_inj hb i) outside)
    (fun s=>by rw [R_card y (root_inj hb i) outside];have := card_pos.mpr (nonempty_iff_ne_empty.mpr (mask_ne s));omega)
    (fun s=>by rw [R_card y (root_inj hb i) outside];have n : s.val.card≤4 := (card_le_univ _).trans_eq (by decide);omega)
    (fun s=>(sig B s:ℝ)) (A b j) (cell_cond hb j) pos
  simp only [a,e,sum_const,card_univ,mask_card,nsmul_eq_mul,Nat.cast_ofNat,mul_one] at h
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have card : (0:ℝ)<(A b j).card := Nat.cast_pos.mpr pos.card_pos
  let B0 : ℝ := 15+2^4*6000*(1/√(p:ℝ))*15^2
  change 1/((A b j).card:ℝ)*(∑v∈A b j, score y B t v^2)≤((p:ℝ)/2^4/(A b j).card)*(1/√(p:ℝ))^2*B0 at h
  have eq : ((p:ℝ)/2^4/(A b j).card)*(1/√(p:ℝ))^2*B0=1/(A b j).card*(B0/16) := by
    rw [div_pow,one_pow,Real.sq_sqrt pp.le];field_simp [card.ne',pp.ne'];ring
  rw [eq] at h
  exact le_of_mul_le_mul_left h (one_div_pos.mpr card)

theorem score_energy (hp : cutoff≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (moving : MovingRoot)
    {b : Flat p} (hb : Function.Injective b) (i j : I) (t : ZMod p) (out : t∉M b) :
    ∑v∈A b j,(score (root hb i) (w hb i) t v)^2 ≤ 1 := by

  apply (score_energy_raw (by omega) moving hb i j t out (positive hp W hb j)).trans
  have rr : 1/√(p:ℝ)≤1/10^30 := by simpa only [one_div] using rate hp
  linarith only [rr]

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Trace
