module

public import Supplement.PhysicalSelectedJointNonrootPacket
public import Supplement.PhysicalSelectedJointSingletonSite

/-! Extract the root law from a selected middle reference at one native atom.
The discarded nonroot packet pays its actual mass times the singleton E1 price. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.TheoremC Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor
  Sarkozy.MainAnchor Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.PartV Sarkozy.PaperFrame Sarkozy.DensityFibre
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.RecordInduction.Production
  Sarkozy.BracketEnergy Sarkozy.EnvelopeEnergiesPaper Sarkozy.FourierArithmetic Sarkozy.Structured
  Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.IndexSupport Sarkozy.EnvelopeInputs Sarkozy.Functional
  Sarkozy.EnvelopeSteps Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.OpsVariance Sarkozy.Variance
  Sarkozy.TheoremCBlock Sarkozy.MainFinal Sarkozy.DensityUpgrade Sarkozy.SignedComponents
  Sarkozy.FirstStagePaper Sarkozy.MiddleRecords Sarkozy.PartVRecords
open scoped Topology

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  (U : UpperRecordInputs hW A) {G : Refinement (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily}
  {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (I := (U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices).toFamily)
    (prefixOnly (I := U.toPrefix (hMR := hMR) (hFour := hFour) ChosenMiddle.prices) G) d)

local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "Qc" => cliqueConstant paperM0 paperEP
local notation "Fₗ" => blockLift paperM0 blocks paperTail

private theorem insertion_apply {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (μ : ∀ j,SlotMeasure (X j)) (b : J)
    (F : (∀ j,X j) → ℝ) (K : SlotMeasure (X b)) :
    insertionEnergy μ b F K = diagonalIntegral (tensorLaw (Function.update μ b K)) F := rfl

private theorem insertion_self {J : Type} [Fintype J] [DecidableEq J] {X : J → Type}
    [∀ j,Fintype (X j)] [∀ j,DecidableEq (X j)] (μ : ∀ j,SlotMeasure (X j)) (b : J)
    (F : (∀ j,X j) → ℝ) :
    insertionEnergy μ b F (μ b) = diagonalIntegral (tensorLaw μ) F := by
  rw [insertion_apply,Function.update_eq_self]

theorem physical_reference_energy (L : ℕ) (B : Finset ℤ) (a : ScaleAtom L) :
    oneBlockEnergy H L B a ((productionData H).R.law paperTail L a) = (productionData H).Y L B :=
  (insertion_self ((productionData H).R.law paperTail L) a (Fₗ L B)).trans
    (Y_eq_diag (D := productionData H) L B).symm

private theorem singletonVariation (L : ℕ) (a : ScaleAtom L)
    (Λ : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b) :
    selectionVariation L {a} Λ = ∑ z, |lawDensity (Λ a) z| := by
  exact (Finset.prod_coe_sort {a} (fun b : ScaleAtom L => ∑ x,|lawDensity (Λ b) x|)).trans (prod_singleton ..)

/-- A unit-moment insertion at any single prefix site pays its actual mass and
selection factor, with one uniform density-linear error. -/
theorem physicalPrefixInsertion_bound :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (β : PartVLaws.PaperAtom Blk) (K : TheoremCBlock.AtomMeasure paperM0 blocks paperTail L (.inl β)),
      IsPositiveRecord K →
      (∀ hv : 0 < totalVariation (lawDensity K),MixedLpBound (variationLaw _ hv) (72/params.densityExponent) 1) →
      |oneBlockEnergy H L B (.inl β) K| ≤ mass K *
        ((1+scaleU blockScale M₀ Qc stageTau L)*selectionFactor decay paperTail (productionData H).S.selPre L (.inl β)*
        (productionData H).Y L B + c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B)) := by
  classical
  obtain ⟨c,hc,ht⟩ := physical_plain_small H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht,physicalPrefix_small U H] with L hL hmax
  intro C hC hi B hB hY β K hpos hm
  let a : ScaleAtom L := .inl β
  let μ := (productionData H).R.law paperTail L
  let Λ := Function.update μ a K
  have hKa : Λ a = K := Function.update_self ..
  have h := hL C hC hi B hB hY {a} Λ (singleton_nonempty a)
    (fun b hb => by obtain rfl := mem_singleton.mp hb; rw [hKa]; exact hpos)
    (fun b hb => by obtain rfl := mem_singleton.mp hb; rw [hKa]; exact hm)
    (fun b hb => Function.update_of_ne (by simpa only [mem_singleton] using hb) ..)
    (hmax {a} (by intro j; simp [a]))
  have hmass : 0 ≤ mass K := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg hpos.1
  rw [singletonVariation,hKa,sum_abs_lawDensity_eq_mass _ hpos.1] at h
  have ha : 0 ≤ decay := by norm_num [decay]
  have hfactor := hselF_of_parity (productionData H) (prefix_pairwise (paper_pairwise L))
    (parity_blockPaperStandingAt _ decay ha recordIndex) (hsel_blockPaperStandingAt _ decay ha recordIndex) L
  have hstep : ((stepR (mods L) {a} 1:ℕ):ℝ)^decay ≤
      selectionFactor decay paperTail (productionData H).S.selPre L a := by
    rw [stepR_rpow_eq_prod_coprime _ (crtModuli_pairwise blocks (paper_pairwise L)),prod_singleton]
    exact hfactor a
  have hz := scaleU_nonneg blockScale M₀ Qc stageTau L
  have hmain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by linarith only [hz] :
    0 ≤ 1+scaleU blockScale M₀ Qc stageTau L)) (Param.counterexample_pos params hC hY).le
  rw [oneBlockEnergy,insertion_apply]
  exact le_trans (a := |diagonalIntegral (tensorLaw Λ) (Fₗ L B)|) h
    (mul_le_mul_of_nonneg_left (add_le_add hmain le_rfl) hmass)

namespace ChosenMiddle

noncomputable abbrev oldRootMeasure {b : Blk} (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  signedIntegral (midComponent (middleBlockFieldLaws (primes b) hn ((root i).law _ hn)) OpsVariance.rootIdx).weight

noncomputable abbrev nonrootMeasure {b : Blk} (i : Fin 33) (hn : MiddleNonempty (primes b)) :=
  nonroot (middleBlockFieldLaws (primes b) hn ((root i).law _ hn)) (pieceWeights i) (1/√(blockLeast b:ℝ))

private theorem reference_congr {b : Blk} (hn : MiddleNonempty (primes b))
    (ρ : FiniteLaw (ZMod 6 × Fin 2 → PartV.BlockLabel (primes b))) (W : MiddleWeights) {r s : ℝ}
    (e : r=s) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    middleBlockReference (primes b) hn ρ W hr = middleBlockReference (primes b) hn ρ W hs := by
  subst s
  rfl

private theorem selected_reference (A : LocalInputs) (w : Target.Weil) (b : Blk) (i : Fin 33)
    (hs : blockSite b = .inl i) :
    let hn := blockNonempty w b
    ((spec A w b).toAtom w).law = middleBlockReference (primes b) hn ((root i).law _ hn) (pieceWeights i)
      (r := 1/√(blockLeast b:ℝ)) (div_nonneg zero_le_one (Real.sqrt_nonneg _)) := by
  intro hn
  have hm (s : Root) (H : RootBounds b i hn s) :
      ((middle A w b i hs s H).toAtom w).law =
        middleBlockReference (primes b) hn (s.law _ hn) (pieceWeights i) (blockScale_pos b).le := by
    cases s <;> rfl
  have aux (v : Site) (hv : blockSite b = v) (he : v = .inl i) :
      ((selectedSite A w b v hv).toAtom w).law =
        middleBlockReference (primes b) hn ((root i).law _ hn) (pieceWeights i) (blockScale_pos b).le := by
    cases v with
    | inl _ => cases Sum.inl.inj he; exact hm _ _
    | inr _ => contradiction
  have hw := aux _ rfl hs
  exact hw.trans (reference_congr hn _ _ (MainFinal.blockScale_eq_inv_sqrt b) _ _)

/-- The actual physical reference decomposes into its selected root and the raw
nonroot packet, with denominator one plus the measured nonroot mass. -/
theorem physical_reference_split (L : ℕ) (b : Blk) (i : Fin 33) (hs : blockSite b = .inl i) :
    let hn := blockNonempty hW b
    let M := nonrootMeasure i hn
    (productionData H).R.law paperTail L (.inl (.inr b)) =
      (1+mass M)⁻¹ • (oldRootMeasure i hn+M) := by
  intro hn M
  have he : (productionData H).R.law paperTail L (.inl (.inr b)) =
      signedIntegral ((spec A hW b).toAtom hW).law.weight := rfl
  rw [he,selected_reference A hW b i hs]
  change signedIntegral (middleReference _ _ _).weight = _
  rw [OpsVariance.middleReference_split,nonroot_mass_eq]

/-- The root-carrying inequality at every actual middle singleton, with the full
selection price and the error multiplied by the nonroot mass. -/
theorem physical_root_carries_singleton :
    ∃ c : ℝ,0 ≤ c ∧ Param.AtCounterexamples params (productionData H).Y (fun L B =>
      ∀ (b : Blk) (i : Fin 33),blockSite b = .inl i →
      let hn := blockNonempty hW b
      let a : ScaleAtom L := .inl (.inr b)
      let h := mass (nonrootMeasure i hn)
      (1+h-(1+scaleU blockScale M₀ Qc stageTau L)*h*selectionFactor decay paperTail (productionData H).S.selPre L a)*
          (productionData H).Y L B - h*(c*(L:ℝ)^(-(1/250:ℝ))*density (blockScale*L) B) ≤
        oneBlockEnergy H L B a (oldRootMeasure i hn)) := by
  obtain ⟨c,hc,ht⟩ := physicalPrefixInsertion_bound U H
  refine ⟨c,hc,?_⟩
  filter_upwards [ht] with L hL
  intro C hC hi B hB hY b i hs hn a h
  let M := nonrootMeasure i hn
  let Γ := oldRootMeasure i hn
  let T := oneBlockEnergy H L B a
  have hp := physical_nonroot_positive i hn ((root i).law _ hn)
    (div_nonneg zero_le_one (Real.sqrt_nonneg (blockLeast b:ℝ)))
  have h0 : 0 ≤ h := TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg hp.1
  have he1 := hL C hC hi B hB hY (.inr b) M hp (physical_nonroot_moment b i hs hn ((root i).law _ hn))
  have hspl : (productionData H).R.law paperTail L a = (1+h)⁻¹ • (Γ+M) :=
    physical_reference_split U H L b i hs
  have he : (productionData H).Y L B = (1+h)⁻¹ * (T Γ+T M) := by
    rw [←physical_reference_energy U H L B a,hspl]
    exact (T.map_smul _ _).trans (congrArg ((1+h)⁻¹ * ·) (map_add T Γ M))
  have hmass : (1+h)*(productionData H).Y L B = T Γ+T M := by
    rw [he,←mul_assoc,mul_inv_cancel₀ (show 1+h ≠ 0 by linarith),one_mul]
  have hup := (le_abs_self (T M)).trans he1
  change _ ≤ T Γ
  linear_combination hmass + hup

end ChosenMiddle
end Sarkozy.RecordInduction.Selected.Repair
