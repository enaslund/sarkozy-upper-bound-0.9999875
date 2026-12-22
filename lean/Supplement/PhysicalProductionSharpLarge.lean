module

public import Supplement.PhysicalProductionSharpSums

/-! Large squarefree conductors in the actual signed first-stage product, including every
increment at the initial square-clique primes. -/

@[expose] public section

namespace Sarkozy.RecordInduction.Production

open Finset Sarkozy.Structured Sarkozy.TheoremC Sarkozy.Comparison Sarkozy.DensityChain

/-- Uniform absolute marginals suffice for the original tensor's 72-slot estimate, with no
positivity assumption on any individual tensor factor. -/
theorem signed_tensor_lp {T : Type} [Fintype T] [DecidableEq T] {X : T → Type} [∀ b, Fintype (X b)]
    [∀ b, DecidableEq (X b)] [∀ b, Nonempty (X b)] {Ω : Type} [Fintype Ω] (P : FiniteLaw Ω)
    (K : ∀ b, SlotMeasure (X b)) (hK : ∀ b, selectedMarginalsUniform (lawDensity (K b)))
    (F : Ω → Slot → (∀ b, X b) → ℝ) {price : ℝ}
    (hp : ∀ v, P.expect (fun ω => (FiniteLaw.uniform (∀ b, X b)).moment 72 (F ω v)) ≤ price) :
    P.expect (fun ω => |multilinearIntegral (tensorLaw K) (F ω)|) ≤
      (∏ b, totalVariation (lawDensity (K b)))*price := by
  let ρ := lawDensity (tensorLaw K)
  have hprod : ρ = fun z => ∏ b, lawDensity (K b) (fun v => z v b) :=
    funext (DensityDC.lawDensity_tensorLaw K)
  have hu : selectedMarginalsUniform ρ := hprod ▸ selectedMarginalsUniform_prod _ hK
  have he (ω) : multilinearIntegral (tensorLaw K) (F ω) = ∑ z, ρ z * ∏ v, F ω v (z v) := by
    unfold multilinearIntegral
    exact apply_eq_sum_lawDensity' _ _
  simp_rw [he]
  exact (expect_abs_signed_energy_le_moment P ρ hu F hp).trans_eq (congrArg (· * price) (by rw [hprod,totalVariation_prod]))

end Sarkozy.RecordInduction.Production

namespace Sarkozy.RecordInduction.Selected.Repair

open Filter Finset Function Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.BlockAnchor Sarkozy.MainAnchor
  Sarkozy.MainTarget Sarkozy.PartVLaws Sarkozy.Structured Sarkozy.TheoremC Sarkozy.BracketEnergy
  Sarkozy.BlockSpecPaper Sarkozy.RecordInduction.BlockClosing Sarkozy.PaperFrame Sarkozy.FourierArithmetic
  Sarkozy.Functional Sarkozy.DensityChain Sarkozy.DensityChain2 Sarkozy.EnvelopeInputs Sarkozy.EnvelopeEnergiesPaper
  Sarkozy.IndexSupport Sarkozy.Comparison Sarkozy.DensityFibre Sarkozy.RecordInduction.Production

variable {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle} {A : LocalInputs}
  {I : PrefixFamily hW hMR hFour A} {G : Refinement I.toFamily} {d : LedgerInputs.Channel → ℝ}
  (H : ComplementBounds (prefixOnly G) d)

local notation "D" => productionData H
local notation "blocks" => paperAtomMap blockMap
local notation "mods" => crtModuli paperM0 blocks paperTail
local notation "M₀" => modulus paperPr paperH
local notation "X₀" => Fintype.card (ResidueSpace (blockModulus paperM0 blocks))
local notation "PI" => FiniteLaw.uniform PhysicalQueryIndices

set_option linter.constructorNameAsVariable false in
/-- All large-conductor signed terms in the selected family, summed over the expansion choices.
The estimate is uniform over every integer set, interval and physical query at large scales. -/
theorem production_sharp_large_record_energies :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ L : ℕ in atTop, ∀ (B : Finset ℤ) (i : IntervalChoice)
      (Q : ∀ b,TheoremCBlock.AtomMeasure paperM0 blocks paperTail L b), (∀ b,IsPositiveRecord (Q b)) →
      (∀ b,mass (Q b) ≤ LargeSums.incPrice D L b) → ∀
      (u : Chamber → reservedCut.Half) (t : (productionData H).FS.Tag),
      ∑ f, ∑ σ, ∑ φ ∈ univ.filter (fun φ => ((blockScale*L:ℕ):ℝ)^stageTau < sharpConductor H L φ),
        sharpCoefficient D L t f σ φ * physicalQueryLaw.expect (fun j => (PI).expect
          (productionEnergy H L B (fun b => hpieceK D L Q b (φ b)) u i j)) ≤
      c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B := by
  classical
  let ε : ℝ := 1/2000
  obtain ⟨C,hC,hp⟩ := DensityDC.input_moment_le_density 36 (by norm_num) ε (by norm_num [ε])
  let c := (M₀ : ℝ)^72 * ((X₀ : ℝ)^72 * C * blockScale) * Real.exp (2*(productionData H).SM.bound)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  have hm : 1 ≤ M₀ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  filter_upwards [eventually_scaleConditions blockScale M₀ 1 1 0 0
    (by norm_num [blockScale]) hm le_rfl,eventually_ge_atTop 1] with L hsc hL
  intro B i Q hQ hraw u t
  let T := ((blockScale*L:ℕ):ℝ)^stageTau
  let Z := (M₀ : ℝ)^72 * ((X₀ : ℝ)^72 * C * paperCutoff (blockScale*L)^ε * ((blockScale:ℝ)*density (blockScale*L) B))
  have hZ : 0 ≤ Z := LargeSums.lpB_nonneg hL B hC.le
  have hKL : 1 ≤ blockScale * L := Nat.mul_pos (by norm_num [blockScale]) (by omega)
  have hone (φ : ∀ b, HPiece D L b) :
      physicalQueryLaw.expect (fun j => (PI).expect
        (productionEnergy H L B (fun b => hpieceK D L Q b (φ b)) u i j)) ≤
      selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b)) * Z := by
    let K := fun b => hpieceK D L Q b (φ b)
    let K' := crtLaws blocks (prefix_pairwise (paper_pairwise L)) L K
    apply LargeSums.expect_le_of_weight_ne_zero
    intro j hj
    rw [FiniteLaw.expect_congr _ (productionEnergy_eq_datum H L B K u i j hj)]
    have hu b : selectedMarginalsUniform (lawDensity (K' b)) :=
      variation_marginals_pull _ _ (production_sharp_piece_marginals H L Q hQ b (φ b))
    refine (signed_tensor_lp (PI) K' hu (fun ω v => paperForm (mods L) (paperCutoff (blockScale*L)) B
      (physicalDatum H L u i j ω v)) (price := Z) ?_).trans_eq ?_
    · intro v
      apply FiniteLaw.expect_le_const
      intro ω
      let val := physicalDatum H L u i j ω v
      obtain ⟨hd,hn⟩ := physicalDatum_legal H L u i j ω v
      have hlen : L ≤ val.2.2.1 := hn.elim (fun h => h ▸ Nat.le_mul_of_pos_left L (by norm_num [blockScale])) (fun h => h.ge)
      have hcut := DensityDC.cutoff_conditions_of_scale hsc hKL hlen
      have h := hp (blockModulus paperM0 blocks) (paperTail L) ((productionData H).S.p_prime L) ((productionData H).S.p_inj L)
        (paperCutoff (blockScale*L)) (one_le_paperCutoff hKL) val.2.2.2 hL hlen hcut.1 hcut.2
        (Nat.le_of_dvd (by omega : 0 < M₀) hd) val.2.1 B
      simp only [show (2*36:ℕ) = 72 from rfl,Nat.cast_ofNat] at h
      exact h
    · rw [selectionVariation_eq_raw H L Q]
      exact congrArg (· * Z) (prod_congr rfl fun b _ => sum_abs_lawDensity_pullLaw _ _)
  let vs := fun φ => selectionVariation L (hTermAtoms D L φ) (fun b => hpieceK D L Q b (φ b))
  let large := univ.filter (fun φ => T < sharpConductor H L φ)
  have hsum := production_sharp_record_large_variation H L Q hQ hraw t (LargeSums.stageT_pos L hL)
  calc _ ≤ ∑ f, ∑ σ, ∑ φ ∈ large, (sharpCoefficient D L t f σ φ * vs φ) * Z :=
        sum_le_sum fun f _ => sum_le_sum fun σ _ => sum_le_sum fun φ _ =>
          (mul_le_mul_of_nonneg_left (hone φ) (prod_nonneg fun b _ => abs_nonneg _)).trans_eq (mul_assoc _ _ _).symm
       _ = Z * ∑ f, ∑ σ, ∑ φ ∈ large, sharpCoefficient D L t f σ φ * vs φ := by
          simp_rw [← sum_mul]
          exact mul_comm _ _
       _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hZ).trans (by
          simpa only [one_mul] using LargeSums.final_le (nT := 1) (M0 := (M₀ : ℝ)) (X := (X₀ : ℝ))
            (W := 2*(productionData H).SM.bound) hL zero_le_one hC.le (density_nonneg _ B) (le_refl _))

theorem production_sharp_large_energy_sum :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ L : ℕ in atTop, ∀ (B : Finset ℤ) (left : Bool) (i : IntervalChoice)
      (u : Chamber → reservedCut.Half) (t : (productionData H).FS.Tag),
      let Q := intervalIncrement H left i L
      ∑ f, ∑ σ, ∑ φ ∈ univ.filter (fun φ => ((blockScale*L:ℕ):ℝ)^stageTau < sharpConductor H L φ),
        sharpCoefficient D L t f σ φ * physicalQueryLaw.expect (fun j => (PI).expect
          (productionEnergy H L B (fun b => hpieceK D L Q b (φ b)) u i j)) ≤
      c * (L:ℝ)^(-cancellationDecay) * density (blockScale*L) B := by
  obtain ⟨c,hc,h⟩ := production_sharp_large_record_energies H
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with L hL
  intro B left i
  exact hL B i _ (intervalIncrement_positive H left i L) (intervalIncrement_raw_price H left i L)

end Sarkozy.RecordInduction.Selected.Repair
