module

public import Supplement.SharpFirstFibres
public import Sarkozy.DensityFibre.FibreMoment

/-! The residue-class density of each sharp/spectator fibre averages to the
ambient density. Bounding a square-step model at those densities and the
mean change in fibre energy suffices for the published first stage. -/

@[expose] public section

open Filter Finset
open scoped Topology Classical

namespace Sarkozy.RecordInduction.BlockClosing

open Sarkozy.BlockFrame Sarkozy.CancellationSteps Sarkozy.Comparison Sarkozy.DensityFibre
  Sarkozy.DensityUpgrade Sarkozy.EnvelopeEnergiesPaper Sarkozy.EnvelopeInputsBlock
  Sarkozy.FirstStagePaper Sarkozy.GramBracketPaper Sarkozy.PartVLaws
  Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice

section Model
variable {a : ℝ} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ i, NeZero (m₀ i)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] {p : ∀ L, J L → ℕ}
  [∀ L j, NeZero (p L j)] {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ}
  [∀ q, NeZero (pr q ^ h q)] {E : Type} [Fintype E] [DecidableEq E]

/-- Mean absolute error on the joint sharp and spectator label space. -/
noncomputable def fibreModelError (D : TheoremCBlock.ComparisonData a m₀ blk p pr h E)
    (L : ℕ) (A : Finset ℤ) (f : ∀ b, CPiece D L b) (Z : SharpLabels D L f × SpecLabels D L f → ℝ) : ℝ :=
  coupledMean (fun q : SharpLabels D L f × SpecLabels D L f => |fibreEnergy D L A f q.1 q.2 - Z q|)
end Model

variable {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blockOf : PaperJ0 → Bk}
  {hW : Target.Weil} {hMR : Target.MovingRoot} {hFour : Target.FourCycle}
  {spec : ∀ b, PaperBlockSpec blockOf b} {In : FirstStageInputs blockOf} {Gi : GramInputs blockOf spec}

variable (F : PhysicalRecords hW hMR hFour spec In Gi)
local notation "D" => F.toData

/-- Pointwise domination of a comparison model at the true residue densities,
and the averaged weighted error of replacing the outside energy by that model.
The induction constant is visible at the published first failing scale. -/
def PhysicalRecords.SharpFibreModels : Prop :=
  ∃ η u : ℕ → ℝ, (∀ L, 0 < η L) ∧ Tendsto η atTop (𝓝 0) ∧ (∀ L, 0 ≤ u L) ∧
    Tendsto u atTop (𝓝 0) ∧ ∃ c : ℝ, 0 ≤ c ∧
    AtCounterexamplesC params F.toData.Y (fun C L A =>
      ∀ σ : (∀ b, Option (F.toData.FS.Ib L b)), σ ≠ (fun _ => none) → ∀ j,
      1 ≤ countVec (F.toData.FS.tag L) σ j → ∀ f : (∀ b, CPiece D L b),
      (∀ b, cpieceCoef D L σ j b (f b) ≠ 0) →
      (∀ b, cpieceIsMu D L b (f b) = false → isSharpPiece D L b (f b) = false →
        0 < cpieceW D L b (f b)) →
      ∃ Z : SharpLabels D L f × SpecLabels D L f → ℝ,
        (∀ q, Z q ≤ (1+u L) * C * (L:ℝ)^(-decay) *
          (∏ b ∈ termAtoms D L f, TheoremCBlock.selectionFactor decay paperTail F.toData.S.selPre L b) *
          termFibreDensity D L A f q ^ params.densityExponent) ∧
        (∏ b, cpieceW D L b (f b)) * ((1 + 1/η L)^(params.densityExponent-1) *
          fibreModelError D L A f Z) ≤
          (∏ b, cpieceM D L b (f b)) * remainder c L A)

/-- Passing from the model to the actual moment preserves a density-linear
remainder. The multiplicative error on the principal term tends to zero. -/
theorem PhysicalRecords.sharpFibreMoments_of_models (H : F.SharpFibreModels) : F.SharpFibreMoments := by
  obtain ⟨η,u,hη,hηt,hu,hut,c,hc,hmod⟩ := H
  let θ := params.densityExponent
  have hθ : 1 ≤ θ := by norm_num [θ, params]
  let ε (L : ℕ) := (1+η L)^(θ-1)*(1+u L)-1
  have hfac (L : ℕ) : 1 ≤ (1+η L)^(θ-1) :=
    Real.one_le_rpow (by linarith [hη L]) (sub_nonneg.mpr hθ)
  have hε0 (L : ℕ) : 0 ≤ ε L := by
    dsimp only [ε]; nlinarith [mul_le_mul (hfac L) (show 1 ≤ 1+u L by linarith [hu L])
      (by norm_num) ((zero_le_one.trans (hfac L)))]
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun L => 1+η L) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hηt
    have h2 : Tendsto (fun L => 1+u L) atTop (𝓝 1) := by simpa using tendsto_const_nhds.add hut
    have h3 := ((h1.rpow_const (p := θ-1) (Or.inl one_ne_zero)).mul h2).sub_const 1
    simpa [ε] using h3
  refine ⟨ε,hε0,hεt,c,hc,?_⟩
  filter_upwards [hmod] with L hL
  intro C hC hind A hA hY σ hσ j hj f hf hs
  obtain ⟨Z,hZ,hdiff⟩ := hL C hC hind A hA hY σ hσ j hj f hf hs
  let sel := ∏ b ∈ termAtoms D L f, TheoremCBlock.selectionFactor decay paperTail F.toData.S.selPre L b
  have hsel : 0 ≤ sel := prod_nonneg fun b _ => F.toData.selectionFactor_nonneg L b
  have hC' : 0 ≤ C := by linarith
  have hu' : 0 ≤ 1+u L := by linarith [hu L]
  have hK : 0 ≤ (1+u L)*C*(L:ℝ)^(-decay)*sel := by positivity
  apply coupledFibreMoment_of_model D L A f hθ (hη L) hK Z hZ _ hdiff
  change C*(L:ℝ)^(-decay)*density (blockScale*L) A^θ < F.toData.Y L A at hY
  change (1+η L)^(θ-1) * ((1+u L)*C*(L:ℝ)^(-decay)*sel*density (blockScale*L) A^θ) ≤
    sel*((1+ε L)*F.toData.Y L A)
  have h := mul_le_mul_of_nonneg_left hY.le (mul_nonneg (mul_nonneg (zero_le_one.trans (hfac L)) hu') hsel)
  dsimp only [ε]
  linarith only [h]

end Sarkozy.RecordInduction.BlockClosing
