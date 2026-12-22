module

public import Supplement.SelectedUpperRowDoubleFactors

/-! A signed, pinned operator estimate for each chosen ordinary crossing class. -/
@[expose] public section
open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows Sarkozy.ExtractionK
  Sarkozy.Extraction Sarkozy.Labellings

variable {p : ℕ} [Fact p.Prime]

theorem one_class (hp : 10^14≤p) (W : WeilBound (ZMod p)) (four : FourCycleBound p)
    (M : Finset (ZMod p)) (hM : M.card≤6) (μ : FiniteLaw (Fin 6→ZMod p))
    (hμ : ∀ x, μ.weight x=if x∈tuples M then ((tuples M).card:ℝ)⁻¹ else 0)
    (R : Record) (hc : IsClassDatum E R.dat) (hw : IsWitness E R.dat.1 R.dat.2 R.w) :
    FormBound μ (classKer sign R.dat.1 (free R))
      ((budget R:ℝ)/1000*(1001/1000)*(√(p:ℝ))⁻¹^2) := by
  let V := witV R.w
  let X := witW R.w
  have hV : V.card=2 := by dsimp only [V,witV]; rw [card_image_of_injective _ hw.injective_fst,card_univ,Fintype.card_fin]
  have hX : X.card=2 := by dsimp only [X,witW]; rw [card_image_of_injective _ hw.injective_snd,card_univ,Fintype.card_fin]
  have he := (tiny hp hM (show 0≤4 by decide)).trans_lt (by norm_num : (1/100000:ℝ)<1)
  have hfree (e : Edge) (h : e∈free R) : sign e.1 e.2 ≠ 0 := (mem_filter.mp (mem_sdiff.mp h).1).2
  have hk := IsWitness.rectKer_opBound_twoCycles hw (by omega : p≠2) four sign
    (sign_pm_of_ne_zero signs (fun e he => (mem_filter.mp (hc.1 he)).2))
    (cmp_component_card_le_two (witnessIdx R.dat.1 R.w))
  let m : ℝ := 2^twoCycleCount (witnessIdx R.dat.1 R.w)
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hk' : Influence.OpBound (injTuples (ZMod p) V) (injTuples (ZMod p) X)
      (rectKer sign R.dat.1 V X) (m * Real.sqrt (Fintype.card (ZMod p))^2) := by
    simpa only [m,V,X,witV,witW,ZMod.card] using hk
  apply Coll.formBound_of_normalized μ (tuples M) hμ
  intro f g
  have h := pe_class_sum_le W M (zeroPins p) (fun _ _ => Or.inl rfl)
    (fun _ _ h => False.elim (h rfl)) 0 (fun i => (pin_count i).le)
    (by simpa only [ZMod.card] using he) sign signs R.dat.1 (free R) hfree V X
    (univ \ V) (univ \ X) hV hX (fun _ hi h => (mem_sdiff.mp h).2 hi)
    (fun _ hi h => (mem_sdiff.mp h).2 hi)
    (fun e _ => by by_cases hv : e.1∈V <;> by_cases hx : e.2∈X <;> simp [hv,hx])
    (fun e he => by
      by_contra! h
      simp only [mem_sdiff,mem_univ,true_and,not_not] at h
      have hv := mem_image.mp h.1
      have hx := mem_image.mp h.2
      obtain ⟨a,_,ha⟩ := hv
      obtain ⟨b,_,hb⟩ := hx
      exact hw.ne_of_free he a b (Prod.ext ha hb))
    hm hk' f g
  simp only [ZMod.card,pin_count,sum_const_zero,add_zero] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  let F := peFactor p 6 M.card 0 (zeroPins p) (free R) V X (univ \ V) (univ \ X)
  change m*(√(p:ℝ))⁻¹^2*√(2^(exposure R)*F)/(1-ePin p 6 M.card 0)^2 ≤ _
  have hf := correction hp hM R hV hX
  change √F/(1-ePin p 6 M.card 0)^2 ≤ 1001/1000 at hf
  let t := exposure R
  have hb : m ≤ (if 4≤R.dat.1.card then (2:ℝ) else 1) := CompressedSize.factor_bound hw
  have hbudget : m*√((2:ℝ)^t) ≤ (budget R:ℝ)/1000 := by
    apply (mul_le_mul hb (root_price t) (Real.sqrt_nonneg _) (by split <;> norm_num)).trans_eq
    dsimp only [budget,t]
    push_cast
    split_ifs <;> ring
  calc
    _ = (m*√((2:ℝ)^t))*(√F/(1-ePin p 6 M.card 0)^2)*(√(p:ℝ))⁻¹^2 := by
      rw [Real.sqrt_mul (by positivity : (0:ℝ)≤2^(exposure R))]
      dsimp only [t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hbudget hf
      (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (by positivity)) (sq_nonneg _)

end Sarkozy.RecordInduction.UpperPrime.JointRows.DoubleE.Classes
