module

public import Supplement.PhysicalSelectedJointWeightedSingleton

/-! Physical square-step production for an average of selected product records.
The averaged chamber density may correlate all the selected coordinates. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Production

open Filter Finset Sarkozy.Structured Sarkozy.EnvelopeInputs Sarkozy.DensityMoments Sarkozy.DensityUpgrade
  Sarkozy.DensityFibre Sarkozy.TheoremC Sarkozy.BracketEnergy Sarkozy.BlockFrame

variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ b, NeZero (m₀ b)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {T : ℕ → Type} [∀ L, Fintype (T L)] [∀ L, DecidableEq (T L)]
  {p : ∀ L, T L → ℕ} [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {Et : Type} [Fintype Et] [DecidableEq Et]

omit [DecidableEq P] in
theorem averaged_fibre_model (D : TheoremCBlock.ComparisonData a m₀ blk p pr h Et) (L : ℕ)
    (φ : ∀ b, HPiece D L b) {Ω : Type} [Fintype Ω] (μ : FiniteLaw Ω) (w : Ω → ℝ)
    (Q : Ω → ∀ b,TheoremCBlock.AtomMeasure m₀ blk p L b) {θ R Pr : ℝ} (hθ : 0<θ) (hR : 0≤R)
    (G : Slot → (∀ b,BlockLabel m₀ blk p L b) → ℝ)
    (hm : SelectedWeightMoment (fun r => μ.expect fun z => w z*selectedWeight (hTermAtoms D L φ)
      (fun b => hpieceK D L (Q z) b (φ b)) r) (72/θ) R)
    (hp : HFibrePrice D L φ G θ Pr) :
    |μ.expect (fun z => w z*multilinearIntegral (tensorLaw (fun b => hpieceK D L (Q z) b (φ b))) G)| ≤ R*Pr := by
  let E := hTermAtoms D L φ
  let O := hTermOutside D L φ
  let K (z : Ω) b := hpieceK D L (Q z) b (φ b)
  let V (r : Slot → (b : {b // b ∈ E}) → BlockLabel m₀ blk p L b.val) :=
    multilinearIntegral (signedIntegral O.weight) (fun v y => G v (joinLabels E (r v) y))
  have full (z : Ω) : multilinearIntegral (tensorLaw (K z)) G = ∑ r,selectedWeight E (K z) r * V r := by
    rw [multilinearIntegral_tensorLaw_eq_structuredEnergy E (K z) O (hTermOutside_weight D L (Q z) φ) (FiniteLaw.uniform Unit) G]
    simp only [structuredEnergy,FiniteLaw.expect_const];rfl
  have swap : μ.expect (fun z => w z*multilinearIntegral (tensorLaw (K z)) G) =
      ∑ r,(μ.expect fun z => w z*selectedWeight E (K z) r)*V r := by
    simp only [full,FiniteLaw.expect,mul_sum,sum_mul]
    rw [sum_comm];exact sum_congr rfl fun r _ => sum_congr rfl fun z _ => by ring
  exact (congrArg abs swap).le.trans (weighted_selected_fibre_model D L φ hθ hR G _ hm hp)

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
local notation "Fₗ" => blockLift paperM0 blocks paperTail

private theorem weighted_approx {Ω : Type} [Fintype Ω] (μ : FiniteLaw Ω) (w F G : Ω → ℝ) (hw : ∀ z,0≤w z)
    {e A : ℝ} (h : ∀ z,|F z-G z|≤e) (hG : |μ.expect (fun z => w z*G z)|≤A) :
    μ.expect (fun z => w z*F z) ≤ A+μ.expect w*e := by
  have hb (z : Ω) : w z*F z ≤ w z*G z+w z*e := by
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [le_abs_self (F z-G z),h z]) (hw z)
  exact (μ.expect_mono hb).trans ((le_of_eq ((μ.expect_add _ _).trans (congrArg (_+·) (μ.expect_mul_const _ _)))).trans
    (add_le_add ((le_abs_self _).trans hG) le_rfl))

/-- One uniform integer-set estimate for any common weight on finitely many
configurations. Each configuration uses positive, unit-mass selected records
and the actual reference outside. -/
theorem physical_weighted_family :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (E : Finset (ScaleAtom L)) (Ω : Type) [Fintype Ω] (μ : FiniteLaw Ω) (w : Ω → ℝ)
      (K : Ω → ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) (R : ℝ),
      E.Nonempty → (∀ z,0 ≤ w z) → 0 ≤ R →
      (∀ z b,b∈E → IsPositiveRecord (K z b) ∧ mass (K z b)=1) →
      (∀ z b,b∉E → K z b=(productionData H).R.law paperTail L b) →
      SelectedWeightMoment (fun r => μ.expect fun z => w z*selectedWeight E (K z) r) (72/params.densityExponent) R →
      (∏ b,((if b∈E then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤ ((blockScale*L:ℕ):ℝ)^stageTau →
      μ.expect (fun z => w z*diagonalIntegral (tensorLaw (K z)) (Fₗ L B)) ≤
        R*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) E 1:ℕ):ℝ)^decay) +
        μ.expect w*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨c,hc,hr⟩ := production_sharp_record_density H
  refine ⟨c,hc,?_⟩
  filter_upwards [hr,production_sharp_fibre_price H,eventually_ge_atTop 1] with L hraw hprice hL
  intro C hC hi B hB hY E Ω inst μ w K R hE hw hR hpos hoff hm hsmall
  let φ (b : ScaleAtom L) : HPiece D L b := if b∈E then .inr (.inr ()) else .inl none
  let Q (z : Ω) (b : ScaleAtom L) := if b∈E then K z b else 0
  let Ks (z : Ω) (b : ScaleAtom L) := hpieceK D L (Q z) b (φ b)
  have hf : hTermAtoms D L φ=E := by
    ext b
    simp only [hTermAtoms,mem_filter,mem_univ,true_and]
    by_cases hb : b∈E <;> simp [hpieceIsMu,φ,hb]
  have hQ (z : Ω) (b : ScaleAtom L) : IsPositiveRecord (Q z b) := by
    by_cases hb : b∈E
    · simpa only [Q,hb,ite_true] using (hpos z b hb).1
    · simpa only [Q,hb,ite_false] using (isPositiveRecord_zero (X:=BlockLabel paperM0 blocks paperTail L b))
  have hKs (z : Ω) : Ks z=K z := by
    funext b
    by_cases hb : b∈E
    · simp [Ks,φ,Q,hb,hpieceK]
    · simp only [Ks,φ,Q,hb,ite_false,hoff z b hb];rfl
  have hvar (z : Ω) : selectionVariation L (hTermAtoms D L φ) (Ks z)=1 := by
    rw [hf,hKs];apply prod_eq_one;intro b _
    exact (sum_abs_lawDensity_eq_mass _ (hpos z b.val b.property).1.1).trans (hpos z b.val b.property).2
  let u := (productionData H).S.Q.u
  let i : IntervalChoice := some (∅,0)
  let j : Chamber → QueryDepth paperPr paperH := fun _ _ => 0
  let ω : PhysicalQueryIndices := Classical.choice inferInstance
  let dat := physicalDatum H L u i j ω
  have hd : dat=fun _ => wholeDatum L := by
    funext v
    simp only [dat,i,physicalDatum,fixSlots,slotDatum,fixDatum,notMem_empty,ite_false]
    split <;> rfl
  have hs : (∏ b,((if b∈hTermAtoms D L φ then atomQ blocks paperTail paperPP paperEP L b else 1 : ℕ):ℝ)) ≤
      ((blockScale*L:ℕ):ℝ)^stageTau := hf.symm ▸ hsmall
  let G := sharpModelInput L B (hTermAtoms D L φ) dat
  let model (z : Ω) := multilinearIntegral (tensorLaw (Ks z)) G
  have hmix : SelectedWeightMoment (fun r => μ.expect fun z => w z*selectedWeight (hTermAtoms D L φ) (Ks z) r) (72/params.densityExponent) R := by
    rw [show Ks=K from funext hKs,hf]
    exact hm
  have hp := hprice C hC hi B hB hY φ u i j ω (hf.symm ▸ hE) hs
  have hmodel := averaged_fibre_model D L φ μ w Q (by norm_num [params]) hR G hmix hp
  have hleast : IsLeastCounterexample (productionData H).Y decay params.densityExponent C L B := ⟨hB,hY,hi⟩
  have hα := hleast.density_pos (by norm_num [params]) (dataY_empty D L).le
  have ha : |μ.expect (fun z => w z*model z)| ≤ R*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*((stepR (mods L) E 1:ℕ):ℝ)^decay) := by
    change _ ≤ R*((1+scaleU blockScale M₀ Qc stageTau L)*(productionData H).Y L B*slotMeanPrice (mods L) _ L B dat) at hmodel
    simpa only [hf,hd,whole_price _ E L hL B hB.1 hα] using hmodel
  apply weighted_approx μ w _ model hw _ ha
  intro z
  let ν := tensorLaw (crtLaws blocks (prefix_pairwise (paper_pairwise L)) L (Ks z))
  have he : model z=multilinearIntegral ν (fun v => squareModelForm (mods L) (hTermAtoms D L φ) B (dat v)) := by
    rw [show model z = multilinearIntegral (tensorLaw (Ks z)) G from rfl,multilinearIntegral_crt blocks (prefix_pairwise (paper_pairwise L)) L (Ks z)]
    exact congrArg (multilinearIntegral ν) (funext fun v => funext fun y =>
      congrArg (squareModelForm (mods L) (hTermAtoms D L φ) B (dat v)) (Equiv.symm_apply_apply _ y))
  have hdif := hraw B i (Q z) (hQ z) φ u j ω hs
  change |multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (dat v))-_| ≤
    c*selectionVariation L (hTermAtoms D L φ) (Ks z)*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B at hdif
  rw [hvar,mul_one,←he] at hdif
  have hfull : multilinearIntegral ν (fun v => paperForm (mods L) (paperCutoff (blockScale*L)) B (dat v))=
      diagonalIntegral (tensorLaw (K z)) (Fₗ L B) := by
    rw [hd,←hKs z,diagonalIntegral_blockLift_eq_crt blocks L (paper_pairwise L)]
    simp only [←unchangedInput_eq_paperForm]
    rfl
  rwa [hfull] at hdif

end Sarkozy.RecordInduction.Selected.Repair
