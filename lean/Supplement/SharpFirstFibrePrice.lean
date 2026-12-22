module

public import Sarkozy.EnvelopeEnergiesPaper.SharpFirstCoupled

/-! A pointwise sharp first-stage term uses the folds and spectator moments
at its own scale. The per-term fibre estimate is needed only for choices with
positive spectator mass. -/

@[expose] public section

open Filter Finset Function
open scoped Topology BigOperators

namespace Sarkozy.EnvelopeEnergiesPaper

open Sarkozy.EnvelopeInputsBlock
open Sarkozy.Param (Params)
open Sarkozy.BlockFrame
open Sarkozy.IndexSupport Sarkozy.Functional Sarkozy.TheoremC Sarkozy.Structured
  Sarkozy.PaperFrame Sarkozy.Comparison Sarkozy.RecordExpansion Sarkozy.RecordExpansion.Choice
  Sarkozy.DensityMoments Sarkozy.DensityUpgrade ReflectionCut

variable {a : ℝ}
variable {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {m₀ : J₀ → ℕ} [∀ i, NeZero (m₀ i)]
  {Bk : Type} [Fintype Bk] [DecidableEq Bk] {blk : J₀ → Bk}
  {J : ℕ → Type} [∀ L, Fintype (J L)] [∀ L, DecidableEq (J L)] {p : ∀ L, J L → ℕ}
  [∀ L j, NeZero (p L j)]
  {P : Type} [Fintype P] [DecidableEq P] {pr h : P → ℕ} [∀ q, NeZero (pr q ^ h q)]
  {E : Type} [Fintype E] [DecidableEq E]

variable {D : TheoremCBlock.ComparisonData a m₀ blk p pr h E}

omit [DecidableEq P] in
/-- The local folded law estimate for one term with its concrete record moments. -/
theorem term_bound_of_fibre_price (L : ℕ) {θ ε c₁ : ℝ} (hθ : 0 < θ)
    (fold : ∀ b i, SharpFoldData (D.FS.cut (D.FS.tag L b i)) (D.FS.κ L b i)
      (D.FS.κ' L b i - D.FS.κ L b i) (D.FS.dconst L b i) θ)
    (spectator : ∀ b (x : CPiece D L b), cpieceIsMu D L b x = false →
      isSharpPiece D L b x = false → RecordMoment (cpieceK D L b x) θ)
    (A : Finset ℤ) {σ : ∀ b, Option (D.FS.Ib L b)} {j : D.FS.Tag} (f : ∀ b, CPiece D L b)
    (hf : ∀ b, cpieceCoef D L σ j b (f b) ≠ 0)
    (hFP : (∀ b, cpieceIsMu D L b (f b) = false → isSharpPiece D L b (f b) = false →
        0 < cpieceW D L b (f b)) → CoupledFibrePrice D L A f θ ε c₁) :
    |diagonalIntegral (tensorLaw fun b => cpieceK D L b (f b)) (blockLift m₀ blk p L A)| ≤
      (∏ b, cpieceG D L b (f b)) * ((1 + ε) * D.Y L A) +
        (∏ b, cpieceM D L b (f b)) * remainder c₁ L A := by
  by_cases hz : ∃ b, cpieceIsMu D L b (f b) = false ∧ isSharpPiece D L b (f b) = false ∧
      cpieceW D L b (f b) = 0
  · -- a spectator of mass `0`: the term vanishes, and so do both prices
    obtain ⟨b0, h1, h2, h3⟩ := hz
    obtain ⟨hK, hW, hG, hM⟩ := spectator_facts D L b0 (f b0) h1 h2
    have hG0 : ∏ b, cpieceG D L b (f b) = 0 :=
      Finset.prod_eq_zero (mem_univ b0) (by rw [hG, h3, zero_mul])
    have hM0 : ∏ b, cpieceM D L b (f b) = 0 := Finset.prod_eq_zero (mem_univ b0) (by rw [hM, h3])
    have hY0 : diagonalIntegral (tensorLaw fun b => cpieceK D L b (f b))
        (blockLift m₀ blk p L A) = 0 := by
      unfold diagonalIntegral multilinearIntegral
      rw [RecordExpansion.tensorLaw_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      rw [Finset.prod_eq_zero (mem_univ b0) (lawDensity_eq_zero_of_mass hK (hW ▸ h3) _),
        zero_mul]
    rw [hY0, hG0, hM0]
    simp
  · push Not at hz
    obtain ⟨av, bv, r, hav, hbv, hZ, hQ, hr⟩ := hFP
      (fun b h₁ h₂ => lt_of_le_of_ne (cpieceW_nonneg D L b _) (hz b h₁ h₂).symm)
    have hS : ∀ b : {b' // b' ∈ termSharp D L f}, isSharpPiece D L b.1.1 (f b.1.1) = true := by
      intro b
      have := b.2
      simpa [termSharp] using this
    let idx : ∀ b : {b' // b' ∈ termSharp D L f}, D.FS.Ib L b.1.1 :=
      fun b => sharpIdx D L b.1.1 (f b.1.1) (hS b)
    have hfx : ∀ b : {b' // b' ∈ termSharp D L f}, f b.1.1 = Sum.inr (idx b, none) :=
      fun b => eq_of_isSharpPiece D L b.1.1 (f b.1.1) (hS b)
    have htag : ∀ b : {b' // b' ∈ termSharp D L f}, D.FS.tag L b.1.1 (idx b) = j :=
      fun b => tag_of_coef D L (hfx b) (hf b.1.1)
    have hT1 : ∀ b : {b' // b' ∉ termSharp D L f}, cpieceIsMu D L b.1.1 (f b.1.1) = false :=
      fun b => (Finset.mem_filter.mp b.1.2).2
    have hT2 : ∀ b : {b' // b' ∉ termSharp D L f}, isSharpPiece D L b.1.1 (f b.1.1) = false := by
      intro b
      have := b.2
      simpa [termSharp] using this
    have hm : ∀ b : {b' // b' ∉ termSharp D L f}, 0 < cpieceW D L b.1.1 (f b.1.1) :=
      fun b => lt_of_le_of_ne (cpieceW_nonneg D L _ _) (hz b.1.1 (hT1 b) (hT2 b)).symm
    have hspec : ∀ b : {b' // b' ∉ termSharp D L f},
        ∃ κh : FiniteLaw (Slot → BlockLabel m₀ blk p L b.1.1),
          (∀ z, κh.weight z = lawDensity (cpieceK D L b.1.1 (f b.1.1)) z /
            cpieceW D L b.1.1 (f b.1.1)) ∧ MixedLpBound κh (72 / θ) 1 := by
      intro b
      obtain ⟨_, hW, _, _⟩ := spectator_facts D L b.1.1 (f b.1.1) (hT1 b) (hT2 b)
      rw [hW]
      exact spectator b.1.1 (f b.1.1) (hT1 b) (hT2 b) (hW ▸ hm b)
    choose κhat hκhat hmκ using hspec
    have hcoupled := EnvelopeInputs.abs_diagonalIntegral_coupled_le_atoms
      (Xa := BlockLabel m₀ blk p L) (termAtoms D L f) (termSharp D L f)
      (fun b => cpieceK D L b (f b)) (termOutside D L f) (termOutside_weight L f)
      (blockLift m₀ blk p L A) (D.FS.cut j)
      (fun b => D.FS.κ L b.1.1 (idx b)) (fun b => D.FS.dconst L b.1.1 (idx b))
      (fun b => (fold b.1.1 (idx b)).π) (fun b => (fold b.1.1 (idx b)).κs)
      (fun b => (fold b.1.1 (idx b)).Ks) (fun b => (fold b.1.1 (idx b)).prob)
      (fun b => by
        change cpieceK D L b.1.1 (f b.1.1) = _
        rw [cpieceK_of_eq_sharp D L (hfx b)]
        exact (fold b.1.1 (idx b)).dec_ζ)
      (fun b s => by
        rw [← htag b]
        exact (fold b.1.1 (idx b)).sharp s)
      (fun b => TheoremCBlock.ComparisonData.mass_nonneg_of_nonneg (D.FS.κ_pos L b.1.1 _).1)
      (fun b => D.FS.dconst_nonneg L b.1.1 _) hθ
      (termOutside_positive L f (D.FS.cut_family j)) (termOutside_holder L f)
      (fun b => (fold b.1.1 (idx b)).lp) (fun b => (fold b.1.1 (idx b)).lm)
      (fun b x => by
        rw [← htag b]
        exact (fold b.1.1 (idx b)).hlp x)
      (fun b x => by
        rw [← htag b]
        exact (fold b.1.1 (idx b)).hlm x)
      (fun b => (fold b.1.1 (idx b)).mp) (fun b => (fold b.1.1 (idx b)).mm)
      (fun b => cpieceW D L b.1.1 (f b.1.1)) hm κhat hκhat hmκ hav hbv hZ
    have hW := prod_cpieceW_split L f idx hfx
    have hWnn : 0 ≤ ∏ b, cpieceW D L b (f b) :=
      Finset.prod_nonneg fun b _ => cpieceW_nonneg D L b _
    have hG := prod_cpieceG_eq D L f
    set W := ∏ b, cpieceW D L b (f b) with hWdef
    set Sel := ∏ b ∈ termAtoms D L f, TheoremCBlock.selectionFactor a p D.S.selPre L b
    set Q := (∏ v, bv v) * ∏ v, coupledMean
      (fun q : SharpLabels D L f × SpecLabels D L f => av v q.1 q.2) ^ (θ / 72)
    have hY : |diagonalIntegral (tensorLaw fun b => cpieceK D L b (f b))
        (blockLift m₀ blk p L A)| ≤ W * Q := by
      rw [hW]
      refine hcoupled.trans (le_of_eq ?_)
      simp only [Q]
      ring
    have hG' : ∏ b, cpieceG D L b (f b) = W * Sel := hG
    rw [hG']
    calc _ ≤ W * Q := hY
      _ ≤ W * (Sel * ((1 + ε) * D.Y L A) + r) := mul_le_mul_of_nonneg_left hQ hWnn
      _ = W * Sel * ((1 + ε) * D.Y L A) + W * r := by ring
      _ ≤ _ := by linarith

end Sarkozy.EnvelopeEnergiesPaper
