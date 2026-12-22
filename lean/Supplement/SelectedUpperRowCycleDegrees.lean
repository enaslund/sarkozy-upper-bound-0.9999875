module

public import Supplement.SelectedUpperRowCycleRestriction
public import Sarkozy.L20Cap.Kernel

/-! The unrestricted row and column masses of the six-cycle on injective outer triples. -/
@[expose] public section

open scoped BigOperators
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE

open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.JointRows
  Sarkozy.ExtractionK Sarkozy.Labellings Sarkozy.Peyre Sarkozy.JointRows.PaleyGauss

variable {p : ℕ} [Fact p.Prime]

def orient (reverse : Bool) := if reverse then pinSwap sign else sign

noncomputable def bulk (rev : Bool) (x y : Fin 3 → ZMod p) : ℝ :=
  ∏ j, pinOmega (orient rev) x j (y j)

theorem bulk_swap (x y : Fin 3 → ZMod p) : bulk false y x = bulk true x y := by
  simp only [bulk,orient,Bool.false_eq_true,↓reduceIte,pinOmega,pinNY_swap]
  unfold pinNY pinNX
  rw [pin_prod_pairs sign]
  refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
  simp only [pinSwap,Int.cast_neg]
  congr 3
  ring

theorem raw_swap (x y : Fin 3 → ZMod p) : Coll.rawKer sign y x = Coll.rawKer (orient true) x y := by
  have h := Coll.rawKer_add_pinKer sign y x
  change _ = bulk false y x at h
  have h' := Coll.rawKer_add_pinKer (orient true) x y
  change _ = bulk true x y at h'
  rw [bulk_swap,pinKer_swap] at h
  change Coll.rawKer sign y x = Coll.rawKer (pinSwap sign) x y
  change Coll.rawKer (pinSwap sign) x y + pinKer (pinSwap sign) x y = bulk true x y at h'
  linarith

private theorem degrees (rev : Bool) (j : Fin 3) : (pinNY (orient rev) j).card = 2 := by
  cases rev <;> fin_cases j <;> decide +kernel

private theorem edge_value (rev : Bool) (i j : Fin 3) (h : i ∈ pinNY (orient rev) j) :
    orient rev i j = if rev then -1 else 1 := by
  cases rev <;> simp [orient,pinSwap,pinNY,sign] at h ⊢ <;> aesop

private theorem one_sum (hp3 : p%4=3) (a : ZMod p) : ∑ z, chiR p (z-a) = 0 := by
  rw [Fintype.sum_equiv (Equiv.subRight a) (fun z => chiR p (z-a)) (fun z => chiR p z) (fun _ => rfl)]
  unfold chiR
  rw [← Int.cast_sum,quadraticChar_sum_zero (ringChar_ne_two hp3),Int.cast_zero]

private theorem two_mean (hp3 : p%4=3) {a b : ZMod p} (hab : a≠b) (s : ℝ) (hs : s^2=1) :
    (FiniteLaw.uniform (ZMod p)).expect (fun t =>
      (1+s*chiR p (t-a))*(1+s*chiR p (t-b))) = 1-(p:ℝ)⁻¹ := by
  have h (t : ZMod p) : (1+s*chiR p (t-a))*(1+s*chiR p (t-b)) =
      1+s*chiR p (t-a)+s*chiR p (t-b)+chiR p (t-a)*chiR p (t-b) := by
    linear_combination (chiR p (t-a)*chiR p (t-b))*hs
  have h₂ : (∑ t, chiR p (t-a)*chiR p (t-b)) = -1 := by
    simpa only [chiR,L20Cap.chi,hab,↓reduceIte] using
      L20Cap.sum_chi_mul_chi (PaleyGauss.ringChar_ne_two hp3) a b
  rw [FiniteLaw.expect_uniform]
  simp only [h,sum_add_distrib,←mul_sum,one_sum hp3,h₂,mul_zero,add_zero,sum_const,card_univ,
    ZMod.card,nsmul_eq_mul,mul_one]
  have hp0 : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp
  ring

theorem bulk_mass (hp3 : p%4=3) (rev : Bool) (x : Fin 3 → ZMod p) (hx : Function.Injective x) :
    (productLaw p).expect (bulk rev x) = (1-(p:ℝ)⁻¹)^3 := by
  have hcol (j : Fin 3) : (FiniteLaw.uniform (ZMod p)).expect (pinOmega (orient rev) x j) = 1-(p:ℝ)⁻¹ := by
    obtain ⟨a,b,hab,hg⟩ := Finset.card_eq_two.mp (degrees rev j)
    have ha := edge_value rev a j (by rw [hg]; simp)
    have hb := edge_value rev b j (by rw [hg]; simp)
    let s : ℝ := if rev then -1 else 1
    have hs : s^2=1 := by cases rev <;> norm_num [s]
    have hcoef (i : Fin 3) (hi : orient rev i j = if rev then -1 else 1) (t : ZMod p) :
        (quadraticChar (ZMod p) ((orient rev i j:ZMod p)*(t-x i)):ℝ) = s*chiR p (t-x i) := by
      rw [hi]
      cases rev
      · simp [s,chiR]
      · simp only [s,↓reduceIte,Int.cast_neg,Int.cast_one,neg_one_mul]
        exact chiR_neg hp3 _
    have heq : pinOmega (orient rev) x j = fun t =>
        (1+s*chiR p (t-x a))*(1+s*chiR p (t-x b)) := by
      funext t
      rw [pinOmega,hg,prod_pair hab,hcoef a ha,hcoef b hb]
    rw [heq]
    exact two_mean hp3 (hx.ne hab) s hs
  change (blockLaw (fun _ : Fin 3 => FiniteLaw.uniform (ZMod p))).expect
    (fun y => ∏ j, pinOmega (orient rev) x j (y j)) = _
  rw [expect_blockLaw_prod]
  simp only [hcol,prod_const,card_univ,Fintype.card_fin]

theorem bulk_bounds (rev : Bool) (x y : Fin 3 → ZMod p) :
    0 ≤ bulk rev x y ∧ bulk rev x y ≤ 64 := by
  refine ⟨prod_nonneg (fun _ _ => pinOmega_nonneg _ _ _ _),?_⟩
  calc
    _ ≤ ∏ _j : Fin 3, (4:ℝ) := prod_le_prod₀ (fun _ _ => pinOmega_nonneg _ _ _ _) fun j _ => by
      calc
        _ ≤ ∏ _i ∈ pinNY (orient rev) j, (2:ℝ) :=
          prod_le_prod₀ (fun _ _ => (pin_one_add_chi _).1) (fun _ _ => (pin_one_add_chi _).2)
        _ = _ := by norm_num [degrees]
    _ = _ := by norm_num

end Sarkozy.RecordInduction.UpperPrime.JointRows.RowFoldE
