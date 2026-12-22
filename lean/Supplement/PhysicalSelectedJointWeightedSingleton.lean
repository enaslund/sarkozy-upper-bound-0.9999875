module

public import Supplement.PhysicalSelectedJointWeightedModel
public import Supplement.PhysicalSelectedJointNativeE1
public import Supplement.PhysicalSelectedJointOneBlock

/-! Production on a single positive record with an unnormalized mixed price.
Its mass pays the density comparison independently of the main moment price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.TheoremC Sarkozy.EnvelopeInputs Sarkozy.DensityMoments
  Sarkozy.BlockFrame Sarkozy.BracketEnergy Sarkozy.FourierArithmetic Sarkozy.Functional

/-- The actual one-site variation moment is the selected-coordinate moment at
that singleton, including after any choice of the other records. -/
theorem selectedWeightMoment_singleton {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] [∀ j,Nonempty (X j)] (a : J)
    (K : ∀ b,SlotMeasure (X b)) {q R : ℝ} (hm : SelectedWeightMoment (lawDensity (K a)) q R) :
    SelectedWeightMoment (selectedWeight {a} K) q R := by
  let e : (∀ b : ({a} : Finset J),X b) ≃ X a := Equiv.piUnique _
  let es : (Slot → ∀ b : ({a} : Finset J),X b) ≃ (Slot → X a) := Equiv.arrowCongr (Equiv.refl _) e
  intro f
  have h := hm (fun v x => f v (e.symm x))
  simp only [uniform_lpNorm_comp_equiv] at h
  rw [←es.sum_comp (fun z => |lawDensity (K a) z| * ∏ v,f v (e.symm (z v)))] at h
  have he (z : Slot → ∀ b : ({a} : Finset J),X b) (v : Slot) : e.symm (es z v) = z v := e.symm_apply_apply _
  have hw (z : Slot → ∀ b : ({a} : Finset J),X b) : selectedWeight {a} K z = lawDensity (K a) (es z) := by
    rw [selectedWeight,Fintype.prod_unique]; rfl
  simpa only [hw,he] using h

/-- The selected one-site total variation is the native mass for a positive record. -/
theorem singleton_variation {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (a : J) (K : ∀ b,SlotMeasure (X b)) (hp : IsNonneg (K a)) :
    (∏ b : ({a} : Finset J), ∑ z,|lawDensity (K b.val) z|) = mass (K a) := by
  rw [Fintype.prod_unique]
  exact sum_abs_lawDensity_eq_mass _ hp

/-- All 72 slots are evaluated on the original interval. The selection price
is the square-step price alone. -/
theorem whole_price {J : Type} [Fintype J] [DecidableEq J] (m : J → ℕ) [∀ j,NeZero (m j)]
    (E : Finset J) (L : ℕ) (hL : 0<L) (B : Finset ℤ) (hB : B ⊆ Icc 1 ((blockScale*L:ℕ):ℤ))
    (hα : 0<density (blockScale*L) B) :
    slotMeanPrice m E L B (fun _ => wholeDatum L) = ((stepR m E 1:ℕ):ℝ)^decay := by
  let R : ℝ := (stepR m E 1:ℕ)
  have hn : (0:ℝ)<((blockScale*L:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by norm_num [blockScale]) hL
  have hp : paperPrice m E (fun _ : Slot => (wholeDatum L).1) (fun _ : Slot => (wholeDatum L).2.2.1) L = fun _ => R := by
    funext v
    change (((blockScale*L:ℕ):ℝ)/(blockScale*L:ℕ))*(stepR m E 1:ℕ) = R
    rw [div_self hn.ne',one_mul]
  have hd (v : Slot) : paperMeanDensity (FiniteLaw.uniform Unit) B (fun _ : Slot => (wholeDatum L).1)
      (fun _ : Slot => (wholeDatum L).2.2.1) (fun _ _ => (wholeDatum L).2.2.2) (fun _ _ => (wholeDatum L).2.1) v =
      density (blockScale*L) B := by
    unfold paperMeanDensity
    rw [FiniteLaw.expect_const]
    exact datumDensity_wholeDatum B hB
  have hroot : R^(decay/72) = (R^decay)^((1:ℝ)/72) := by
    have hR : 0 ≤ R := Nat.cast_nonneg _
    rw [←Real.rpow_mul hR,div_eq_mul_inv,one_div]
  simp only [slotMeanPrice,mainPrice,hp,hd,div_self hα.ne',Real.one_rpow,prod_const_one,mul_one,
    filter_true_of_mem fun _ _ => trivial,hroot]
  exact prod_slot_rpow (R^decay) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PaperFrame Sarkozy.Functional
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.Comparison Sarkozy.Structured
  Sarkozy.FourierArithmetic Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper Sarkozy.DensityFibre
  Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.IndexSupport Sarkozy.RecordInduction.BlockClosing
  Sarkozy.RecordInduction.Production Sarkozy.DensityUpgrade Sarkozy.DensityMoments Sarkozy.OpsVariance

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
private theorem oneblock_update (L : ℕ) (B : Finset ℤ) (a : ScaleAtom L) (K : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a) :
    oneBlockEnergy H L B a K = diagonalIntegral (tensorLaw (Function.update ((productionData H).R.law paperTail L) a K))
      (blockLift paperM0 blocks paperTail L B) := by
  dsimp only [oneBlockEnergy,insertionEnergy,LinearMap.coe_mk,AddHom.coe_mk,Variance.energyAt]

private theorem abs_from_model {x m a e : ℝ} (hm : |m|≤a) (he : |x-m|≤e) : |x|≤a+e := by
  calc |x| = |m+(x-m)| := by congr 1;ring
       _ ≤ _ := (abs_add_le ..).trans (add_le_add hm he)

/-- The original integer-set energy at one selected site, for an arbitrary
positive record of mixed price `R`. Only the actual mass pays the density error. -/
theorem physical_weighted_singleton :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (a : ScaleAtom L) (K : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L a) (R : ℝ),
      IsPositiveRecord K → 0 ≤ R → SelectedWeightMoment (lawDensity K) (72/params.densityExponent) R →
      (∏ b,((if b ∈ ({a} : Finset (ScaleAtom L)) then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤
          ((blockScale*L:ℕ):ℝ)^stageTau →
      |oneBlockEnergy H L B a K| ≤ R*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*
        ((stepR (mods L) {a} 1:ℕ):ℝ)^decay) +
        c*mass K*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) := by
  classical
  obtain ⟨c,hc,hr⟩ := production_sharp_record_density H
  refine ⟨c,hc,?_⟩
  filter_upwards [hr,production_sharp_fibre_price H,eventually_ge_atTop 1] with L hraw hprice hL
  intro C hC hi B hB hY a K R hK hR hm hsmall
  let φ (b : ScaleAtom L) : HPiece D L b := if b=a then .inr (.inr ()) else .inl none
  let Q := Function.update (fun b : ScaleAtom L => (0 : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b)) a K
  let Ks (b : ScaleAtom L) := hpieceK D L Q b (φ b)
  have hQ (b : ScaleAtom L) : IsPositiveRecord (Q b) := by
    by_cases hb : b=a
    · subst b; simpa only [Q,Function.update_self] using hK
    · simpa only [Q,Function.update_of_ne hb] using (isPositiveRecord_zero (X := BlockLabel paperM0 blocks paperTail L b))
  have hE : hTermAtoms D L φ = {a} := by
    ext b
    simp only [hTermAtoms,mem_filter,mem_univ,true_and,mem_singleton]
    by_cases h : b=a <;> simp [φ,h,hpieceIsMu]
  have hKself : Ks a=K := by simp [Ks,φ,hpieceK,Q]
  have hsite : Ks = Function.update ((productionData H).R.law paperTail L) a K := by
    funext b
    by_cases he : b=a
    · subst b; rw [Function.update_self,hKself]
    · simp only [Ks,φ,ite_eq_right he,Function.update_of_ne he]; rfl
  have hmix : SelectedWeightMoment (selectedWeight (hTermAtoms D L φ) Ks) (72/params.densityExponent) R := by
    rw [hE]; apply selectedWeightMoment_singleton; rwa [hKself]
  have hvar : selectionVariation L (hTermAtoms D L φ) Ks = mass K := by
    rw [hE,←hKself]
    exact singleton_variation a Ks (by rw [hKself]; exact hK.1)
  let u := (productionData H).S.Q.u
  let i : IntervalChoice := some (∅,0)
  let j : Chamber → QueryDepth paperPr paperH := fun _ _ => 0
  let ω : PhysicalQueryIndices := Classical.choice inferInstance
  let dat := physicalDatum H L u i j ω
  have hd : dat = fun _ => wholeDatum L := by
    funext v
    simp only [dat,i,physicalDatum,fixSlots,slotDatum,fixDatum,notMem_empty,ite_false]
    split <;> rfl
  have hs : (∏ b,((if b ∈ hTermAtoms D L φ then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤
      ((blockScale*L:ℕ):ℝ)^stageTau := by rwa [hE]
  have hp := hprice C hC hi B hB hY φ u i j ω (by rw [hE]; exact singleton_nonempty a) hs
  have hm₁ := weighted_fibre_model D L φ Q (by norm_num [params]) hR (sharpModelInput L B (hTermAtoms D L φ) dat) hmix hp
  let ν := tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L Ks)
  let model := multilinearIntegral ν (fun v => squareModelForm (mods L) (hTermAtoms D L φ) B (dat v))
  have he : multilinearIntegral (tensorLaw Ks) (sharpModelInput L B (hTermAtoms D L φ) dat) = model := by
    rw [multilinearIntegral_crt blocks (prefix_pairwise (paper_pairwise L)) L Ks]
    exact congrArg (multilinearIntegral ν) (funext fun v => funext fun y =>
      congrArg (squareModelForm (mods L) (hTermAtoms D L φ) B (dat v)) (Equiv.symm_apply_apply _ y))
  have hleast : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B := ⟨hB,hY,hi⟩
  have hα := hleast.density_pos (by norm_num [params]) (dataY_empty D L).le
  have hmain : |model| ≤ R*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) {a} 1:ℕ):ℝ)^decay) := by
    change |multilinearIntegral (tensorLaw Ks) _| ≤ R*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*slotMeanPrice (mods L) _ L B dat) at hm₁
    rwa [he,hE,hd,whole_price _ _ L hL B hB.1 hα] at hm₁
  have hdif := hraw B i Q hQ φ u j ω hs
  change |multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (dat v))-model| ≤
    c*selectionVariation L (hTermAtoms D L φ) Ks*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B at hdif
  rw [hvar] at hdif
  have hfull : multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (dat v)) = oneBlockEnergy H L B a K := by
    rw [hd]
    rw [oneblock_update,←hsite,diagonalIntegral_blockLift_eq_crt blocks L (paper_pairwise L)]
    simp only [←unchangedInput_eq_paperForm]
    rfl
  rw [hfull] at hdif
  exact abs_from_model hmain hdif

end Sarkozy.RecordInduction.Selected.Repair
